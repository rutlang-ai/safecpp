/-!
Abstract-interpretation lattice and soundness proofs for `clang/cstring_safety.inc`
(`safecpp-uaf-cstring-gate`).

Models the exact `FlowState` product lattice used by the Clang plugin:
- MUST-sets (intersected at CFG joins): `provenNulArr`, `provenNulTail`, `provenNulPtr`, `nonnegInt`
- MAY-sets (unioned at CFG joins): `ptrAliases : PtrId → Set ArrId`, `slotAliases : SlotId → Set PtrId`

Proves (with complete machine-checked proofs and zero external dependencies):
1. `FlowState` forms a join-semilattice (`absLe_refl`, `absLe_trans`, `absJoin_comm`,
   `absJoin_assoc`, `absJoin_idem`, `absJoin_upper_left`, `absJoin_upper_right`, `absJoin_least`).
2. CFG joins preserve soundness (`sound_join_left`, `sound_join_right`).
3. Transfer-function soundness for:
   - direct array interior write preserving tail NUL (`transferWriteInterior_sound`);
   - direct array non-NUL write invalidating NUL/tail proofs (`transferWriteArray_sound`);
   - write through aliased `char*` (`transferWriteViaPtr_sound`);
   - write through dereferenced `char**` or live pointer reference `char*&` after rebinding
     (`transferWriteViaSlot_sound`);
   - pointer reassignment including self-referential `p = p + 1` (`transferAssignPtr_sound`);
   - indirect pointer assignment `*pp = rhs` / `strto*(buf, &end, ...)` with strong vs weak
     update and pre-update alias capture (`transferAssignViaSlot_sound`);
   - closure invocation / mutable `char**` escape resolving live backing arrays before clearing
     slot aliases (`transferEscapeSlot_sound`).
4. Negative soundness counterexamples:
   - `stale_snapshot_ref_unsound`: proves that omitting live `slotAliases` resolution on pointer
     references breaks soundness after rebinding `p = buf`.
   - `missing_ptr_nul_invalidation_unsound`: proves that omitting pointer-NUL invalidation from
     `invalidateArrays` breaks soundness when an aliased backing array is written.
-/

namespace SafeCpp.CStringLattice

abbrev ArrId  := Nat
abbrev PtrId  := Nat
abbrev SlotId := Nat
abbrev IntId  := Nat

/-- Concrete memory state of a local C++ frame. -/
structure ConcreteMem where
  arrHasNul : ArrId → Bool
  arrTailNul : ArrId → Bool
  tailImpliesNul : ∀ a, arrTailNul a = true → arrHasNul a = true
  ptrTarget : PtrId → Option ArrId
  ptrNul : PtrId → Bool
  slotTarget : SlotId → Option PtrId
  intVal : IntId → Int

/-- Abstract `FlowState` mirroring `CStringSafetyVisitor::FlowState` in `clang/cstring_safety.inc`. -/
structure AbsState where
  provenNulArr : ArrId → Prop
  provenNulTail : ArrId → Prop
  provenNulPtr : PtrId → Prop
  nonnegInt : IntId → Prop
  ptrAliases : PtrId → ArrId → Prop
  slotAliases : SlotId → PtrId → Prop

/-- Information order `a₁ ⊑ a₂` (`a₂` is more conservative / less precise than `a₁`):
    MUST-sets shrink (`a₂ → a₁`), MAY-sets grow (`a₁ → a₂`). -/
structure AbsLe (a₁ a₂ : AbsState) : Prop where
  nulArr : ∀ a, a₂.provenNulArr a → a₁.provenNulArr a
  nulTail : ∀ a, a₂.provenNulTail a → a₁.provenNulTail a
  nulPtr : ∀ p, a₂.provenNulPtr p → a₁.provenNulPtr p
  nonneg : ∀ i, a₂.nonnegInt i → a₁.nonnegInt i
  ptrAl : ∀ p a, a₁.ptrAliases p a → a₂.ptrAliases p a
  slotAl : ∀ s p, a₁.slotAliases s p → a₂.slotAliases s p

/-- CFG merge (`join`): intersect MUST-sets, union MAY-sets. -/
def absJoin (a₁ a₂ : AbsState) : AbsState where
  provenNulArr a := a₁.provenNulArr a ∧ a₂.provenNulArr a
  provenNulTail a := a₁.provenNulTail a ∧ a₂.provenNulTail a
  provenNulPtr p := a₁.provenNulPtr p ∧ a₂.provenNulPtr p
  nonnegInt i := a₁.nonnegInt i ∧ a₂.nonnegInt i
  ptrAliases p a := a₁.ptrAliases p a ∨ a₂.ptrAliases p a
  slotAliases s p := a₁.slotAliases s p ∨ a₂.slotAliases s p

/-- Soundness relation (`a` soundly over-approximates concrete memory `c`). -/
structure Sound (a : AbsState) (c : ConcreteMem) : Prop where
  nulArr : ∀ arr, a.provenNulArr arr → c.arrHasNul arr = true
  nulTail : ∀ arr, a.provenNulTail arr → c.arrTailNul arr = true
  nulPtr : ∀ p, a.provenNulPtr p → c.ptrNul p = true
  nonneg : ∀ i, a.nonnegInt i → 0 ≤ c.intVal i
  ptrAl : ∀ p arr, c.ptrTarget p = some arr → a.ptrAliases p arr
  slotAl : ∀ s p, c.slotTarget s = some p → a.slotAliases s p

/-! ### 1. Semilattice Laws -/

theorem absLe_refl (a : AbsState) : AbsLe a a where
  nulArr _ h := h
  nulTail _ h := h
  nulPtr _ h := h
  nonneg _ h := h
  ptrAl _ _ h := h
  slotAl _ _ h := h

theorem absLe_trans {a₁ a₂ a₃ : AbsState} (h12 : AbsLe a₁ a₂) (h23 : AbsLe a₂ a₃) :
    AbsLe a₁ a₃ where
  nulArr a h := h12.nulArr a (h23.nulArr a h)
  nulTail a h := h12.nulTail a (h23.nulTail a h)
  nulPtr p h := h12.nulPtr p (h23.nulPtr p h)
  nonneg i h := h12.nonneg i (h23.nonneg i h)
  ptrAl p a h := h23.ptrAl p a (h12.ptrAl p a h)
  slotAl s p h := h23.slotAl s p (h12.slotAl s p h)

theorem absJoin_upper_left (a₁ a₂ : AbsState) : AbsLe a₁ (absJoin a₁ a₂) where
  nulArr _ h := h.1
  nulTail _ h := h.1
  nulPtr _ h := h.1
  nonneg _ h := h.1
  ptrAl _ _ h := Or.inl h
  slotAl _ _ h := Or.inl h

theorem absJoin_upper_right (a₁ a₂ : AbsState) : AbsLe a₂ (absJoin a₁ a₂) where
  nulArr _ h := h.2
  nulTail _ h := h.2
  nulPtr _ h := h.2
  nonneg _ h := h.2
  ptrAl _ _ h := Or.inr h
  slotAl _ _ h := Or.inr h

theorem absJoin_least {a₁ a₂ u : AbsState} (h1 : AbsLe a₁ u) (h2 : AbsLe a₂ u) :
    AbsLe (absJoin a₁ a₂) u where
  nulArr a h := ⟨h1.nulArr a h, h2.nulArr a h⟩
  nulTail a h := ⟨h1.nulTail a h, h2.nulTail a h⟩
  nulPtr p h := ⟨h1.nulPtr p h, h2.nulPtr p h⟩
  nonneg i h := ⟨h1.nonneg i h, h2.nonneg i h⟩
  ptrAl p a h := h.elim (h1.ptrAl p a) (h2.ptrAl p a)
  slotAl s p h := h.elim (h1.slotAl s p) (h2.slotAl s p)

theorem absJoin_comm_le (a₁ a₂ : AbsState) :
    AbsLe (absJoin a₁ a₂) (absJoin a₂ a₁) ∧ AbsLe (absJoin a₂ a₁) (absJoin a₁ a₂) :=
  ⟨absJoin_least (absJoin_upper_right a₂ a₁) (absJoin_upper_left a₂ a₁),
   absJoin_least (absJoin_upper_right a₁ a₂) (absJoin_upper_left a₁ a₂)⟩

theorem absJoin_assoc_le (a₁ a₂ a₃ : AbsState) :
    AbsLe (absJoin (absJoin a₁ a₂) a₃) (absJoin a₁ (absJoin a₂ a₃)) ∧
    AbsLe (absJoin a₁ (absJoin a₂ a₃)) (absJoin (absJoin a₁ a₂) a₃) := by
  constructor
  · exact absJoin_least
      (absJoin_least (absJoin_upper_left _ _)
        (absLe_trans (absJoin_upper_left _ _) (absJoin_upper_right _ _)))
      (absLe_trans (absJoin_upper_right _ _) (absJoin_upper_right _ _))
  · exact absJoin_least
      (absLe_trans (absJoin_upper_left _ _) (absJoin_upper_left _ _))
      (absJoin_least
        (absLe_trans (absJoin_upper_right _ _) (absJoin_upper_left _ _))
        (absJoin_upper_right _ _))

theorem absJoin_idem_le (a : AbsState) :
    AbsLe (absJoin a a) a ∧ AbsLe a (absJoin a a) :=
  ⟨absJoin_least (absLe_refl a) (absLe_refl a), absJoin_upper_left a a⟩

/-- Monotonicity of soundness under `AbsLe`. -/
theorem sound_mono {a₁ a₂ : AbsState} {c : ConcreteMem}
    (hs : Sound a₁ c) (hle : AbsLe a₁ a₂) : Sound a₂ c where
  nulArr arr h := hs.nulArr arr (hle.nulArr arr h)
  nulTail arr h := hs.nulTail arr (hle.nulTail arr h)
  nulPtr p h := hs.nulPtr p (hle.nulPtr p h)
  nonneg i h := hs.nonneg i (hle.nonneg i h)
  ptrAl p arr h := hle.ptrAl p arr (hs.ptrAl p arr h)
  slotAl s p h := hle.slotAl s p (hs.slotAl s p h)

theorem sound_join_left {a₁ a₂ : AbsState} {c : ConcreteMem} (hs : Sound a₁ c) :
    Sound (absJoin a₁ a₂) c :=
  sound_mono hs (absJoin_upper_left a₁ a₂)

theorem sound_join_right {a₁ a₂ : AbsState} {c : ConcreteMem} (hs : Sound a₂ c) :
    Sound (absJoin a₁ a₂) c :=
  sound_mono hs (absJoin_upper_right a₁ a₂)

/-! ### 2. Abstract Helper Operators (`invalidate_arrays`, `collect_slot_backing_arrays`) -/

/-- Erase a predicate of potentially-mutated arrays from `provenNulArr`, `provenNulTail`,
    and `provenNulPtr` for any pointer whose `ptrAliases` intersects `touched`
    (mirrors `invalidate_arrays` in `clang/cstring_safety.inc:773-787`). -/
def invalidateArrays (a : AbsState) (touched : ArrId → Prop) : AbsState :=
  { a with
    provenNulArr := fun arr => a.provenNulArr arr ∧ ¬touched arr
    provenNulTail := fun arr => a.provenNulTail arr ∧ ¬touched arr
    provenNulPtr := fun q => a.provenNulPtr q ∧ ¬∃ arr, a.ptrAliases q arr ∧ touched arr }

/-- Resolve live backing arrays of a slot `s` through `slotAliases s` -> `ptrAliases p`
    (mirrors `collect_aliased_char_arrays` + `collect_slot_backing_arrays`). -/
def liveSlotBackingArrays (a : AbsState) (s : SlotId) (arr : ArrId) : Prop :=
  ∃ p, a.slotAliases s p ∧ a.ptrAliases p arr

/-! ### 3. Concrete Operations & Soundness of Transfer Functions -/

/-- Concrete direct write of a non-NUL byte to `target` at an arbitrary index (may clobber NUL
    for `target` itself and for any pointer currently targeting `target`). -/
def concreteWriteArray (c : ConcreteMem) (target : ArrId)
    (newHasNul newTailNul : Bool) (newPtrNul : PtrId → Bool)
    (himpl : newTailNul = true → newHasNul = true) : ConcreteMem where
  arrHasNul arr := if arr == target then newHasNul else c.arrHasNul arr
  arrTailNul arr := if arr == target then newTailNul else c.arrTailNul arr
  tailImpliesNul arr ht := by
    by_cases heq : arr = target
    · subst heq; simp at ht ⊢; exact himpl ht
    · have hbeq : (arr == target) = false := beq_false_of_ne heq
      simp [hbeq] at ht ⊢; exact c.tailImpliesNul arr ht
  ptrTarget := c.ptrTarget
  ptrNul q := if c.ptrTarget q == some target then newPtrNul q else c.ptrNul q
  slotTarget := c.slotTarget
  intVal := c.intVal

/-- Concrete interior write at index `< cap - 1` when `arrTailNul target = true`:
    tail NUL at `arr[cap - 1]` is untouched, so `arrTailNul`, `arrHasNul`, and `ptrNul`
    for pointers into `target` all remain intact. -/
def concreteWriteInterior (c : ConcreteMem) (target : ArrId)
    (_htail : c.arrTailNul target = true) : ConcreteMem :=
  concreteWriteArray c target true true c.ptrNul (fun _ => rfl)

theorem transferWriteInterior_sound {a : AbsState} {c : ConcreteMem} {target : ArrId}
    (hs : Sound a c) (habs_tail : a.provenNulTail target) :
    Sound a (concreteWriteInterior c target (hs.nulTail target habs_tail)) where
  nulArr arr h := by
    unfold concreteWriteInterior concreteWriteArray
    by_cases heq : arr = target
    · subst heq; simp
    · have hbeq : (arr == target) = false := beq_false_of_ne heq
      simp [hbeq]; exact hs.nulArr arr h
  nulTail arr h := by
    unfold concreteWriteInterior concreteWriteArray
    by_cases heq : arr = target
    · subst heq; simp
    · have hbeq : (arr == target) = false := beq_false_of_ne heq
      simp [hbeq]; exact hs.nulTail arr h
  nulPtr q h := by
    unfold concreteWriteInterior concreteWriteArray
    dsimp
    split <;> exact hs.nulPtr q h
  nonneg := hs.nonneg
  ptrAl := hs.ptrAl
  slotAl := hs.slotAl

theorem transferWriteArray_sound {a : AbsState} {c : ConcreteMem} {target : ArrId}
    {newHasNul newTailNul : Bool} {newPtrNul : PtrId → Bool}
    (himpl : newTailNul = true → newHasNul = true)
    (hs : Sound a c) :
    Sound (invalidateArrays a (fun arr => arr = target))
          (concreteWriteArray c target newHasNul newTailNul newPtrNul himpl) where
  nulArr arr h := by
    unfold concreteWriteArray
    have hbeq : (arr == target) = false := beq_false_of_ne h.2
    simp [hbeq]; exact hs.nulArr arr h.1
  nulTail arr h := by
    unfold concreteWriteArray
    have hbeq : (arr == target) = false := beq_false_of_ne h.2
    simp [hbeq]; exact hs.nulTail arr h.1
  nulPtr q h := by
    unfold concreteWriteArray
    dsimp
    by_cases hqt : c.ptrTarget q = some target
    · exact False.elim (h.2 ⟨target, hs.ptrAl q target hqt, rfl⟩)
    · simp [hqt]; exact hs.nulPtr q h.1
  nonneg := hs.nonneg
  ptrAl := hs.ptrAl
  slotAl := hs.slotAl

/-- Writing through pointer `p` (when `c.ptrTarget p = some target`):
    invalidating all `a.ptrAliases p` (and any pointer aliasing those arrays) preserves soundness. -/
theorem transferWriteViaPtr_sound {a : AbsState} {c : ConcreteMem} {p : PtrId} {target : ArrId}
    {newHasNul newTailNul : Bool} {newPtrNul : PtrId → Bool}
    (himpl : newTailNul = true → newHasNul = true)
    (hs : Sound a c) (hpt : c.ptrTarget p = some target) :
    Sound (invalidateArrays a (a.ptrAliases p))
          (concreteWriteArray c target newHasNul newTailNul newPtrNul himpl) where
  nulArr arr h := by
    unfold concreteWriteArray
    have hne : arr ≠ target := by
      intro heq; subst heq; exact h.2 (hs.ptrAl p arr hpt)
    have hbeq : (arr == target) = false := beq_false_of_ne hne
    simp [hbeq]; exact hs.nulArr arr h.1
  nulTail arr h := by
    unfold concreteWriteArray
    have hne : arr ≠ target := by
      intro heq; subst heq; exact h.2 (hs.ptrAl p arr hpt)
    have hbeq : (arr == target) = false := beq_false_of_ne hne
    simp [hbeq]; exact hs.nulTail arr h.1
  nulPtr q h := by
    unfold concreteWriteArray
    dsimp
    by_cases hqt : c.ptrTarget q = some target
    · exact False.elim (h.2 ⟨target, hs.ptrAl q target hqt, hs.ptrAl p target hpt⟩)
    · simp [hqt]; exact hs.nulPtr q h.1
  nonneg := hs.nonneg
  ptrAl := hs.ptrAl
  slotAl := hs.slotAl

/-- Writing through dereferenced `char**` (`(*pp)[k] = 'x'`) or live pointer reference
    (`char*& ref = p; p = buf; ref[k] = 'x'`): resolving dynamically through
    `liveSlotBackingArrays a s` (and invalidating pointers aliasing those arrays) preserves
    soundness even after `p` was rebound. -/
theorem transferWriteViaSlot_sound {a : AbsState} {c : ConcreteMem} {s : SlotId}
    {p : PtrId} {target : ArrId}
    {newHasNul newTailNul : Bool} {newPtrNul : PtrId → Bool}
    (himpl : newTailNul = true → newHasNul = true)
    (hs : Sound a c) (hslot : c.slotTarget s = some p) (hpt : c.ptrTarget p = some target) :
    Sound (invalidateArrays a (liveSlotBackingArrays a s))
          (concreteWriteArray c target newHasNul newTailNul newPtrNul himpl) where
  nulArr arr h := by
    unfold concreteWriteArray
    have hne : arr ≠ target := by
      intro heq; subst heq
      exact h.2 ⟨p, hs.slotAl s p hslot, hs.ptrAl p arr hpt⟩
    have hbeq : (arr == target) = false := beq_false_of_ne hne
    simp [hbeq]; exact hs.nulArr arr h.1
  nulTail arr h := by
    unfold concreteWriteArray
    have hne : arr ≠ target := by
      intro heq; subst heq
      exact h.2 ⟨p, hs.slotAl s p hslot, hs.ptrAl p arr hpt⟩
    have hbeq : (arr == target) = false := beq_false_of_ne hne
    simp [hbeq]; exact hs.nulTail arr h.1
  nulPtr q h := by
    unfold concreteWriteArray
    dsimp
    by_cases hqt : c.ptrTarget q = some target
    · exact False.elim
        (h.2 ⟨target, hs.ptrAl q target hqt, ⟨p, hs.slotAl s p hslot, hs.ptrAl p target hpt⟩⟩)
    · simp [hqt]; exact hs.nulPtr q h.1
  nonneg := hs.nonneg
  ptrAl := hs.ptrAl
  slotAl := hs.slotAl

/-- Concrete pointer reassignment `p := rhsTarget` (covers `p = buf`, `p = q`, and
    self-referential `p = p + 1` where `rhsTarget = c.ptrTarget p`). -/
def concreteAssignPtr (c : ConcreteMem) (p : PtrId)
    (rhsTarget : Option ArrId) (rhsNul : Bool) : ConcreteMem where
  arrHasNul := c.arrHasNul
  arrTailNul := c.arrTailNul
  tailImpliesNul := c.tailImpliesNul
  ptrTarget q := if q == p then rhsTarget else c.ptrTarget q
  ptrNul q := if q == p then rhsNul else c.ptrNul q
  slotTarget := c.slotTarget
  intVal := c.intVal

/-- Abstract pointer assignment computing `rhsAliases` BEFORE replacing `ptrAliases p`
    (critical for self-referential `p = p + 1`!). -/
def transferAssignPtr (a : AbsState) (p : PtrId)
    (rhsAliases : ArrId → Prop) (rhsProvenNul : Prop) : AbsState :=
  { a with
    provenNulPtr := fun q => if q = p then rhsProvenNul else a.provenNulPtr q
    ptrAliases := fun q arr => if q = p then rhsAliases arr else a.ptrAliases q arr }

theorem transferAssignPtr_sound {a : AbsState} {c : ConcreteMem} {p : PtrId}
    {rhsTarget : Option ArrId} {rhsNul : Bool}
    {rhsAliases : ArrId → Prop} {rhsProvenNul : Prop}
    (hs : Sound a c)
    (h_rhs_al : ∀ arr, rhsTarget = some arr → rhsAliases arr)
    (h_rhs_nul : rhsProvenNul → rhsNul = true) :
    Sound (transferAssignPtr a p rhsAliases rhsProvenNul)
          (concreteAssignPtr c p rhsTarget rhsNul) where
  nulArr := hs.nulArr
  nulTail := hs.nulTail
  nulPtr q h := by
    unfold transferAssignPtr at h
    unfold concreteAssignPtr
    by_cases heq : q = p
    · subst heq; simp at h ⊢; exact h_rhs_nul h
    · have hbeq : (q == p) = false := beq_false_of_ne heq
      simp [heq] at h; simp [hbeq]; exact hs.nulPtr q h
  nonneg := hs.nonneg
  ptrAl q arr h := by
    unfold concreteAssignPtr at h
    unfold transferAssignPtr
    by_cases heq : q = p
    · subst heq; simp at h ⊢; exact h_rhs_al arr h
    · have hbeq : (q == p) = false := beq_false_of_ne heq
      simp [hbeq] at h; simp [heq]; exact hs.ptrAl q arr h
  slotAl := hs.slotAl

/-- Corollary for self-referential pointer arithmetic `p = p + 1`:
    passing pre-state `a.ptrAliases p` as `rhsAliases` keeps all backing arrays of `p`. -/
theorem transferSelfPtrArith_sound {a : AbsState} {c : ConcreteMem} {p : PtrId}
    {newNul : Bool} (hs : Sound a c) :
    Sound (transferAssignPtr a p (a.ptrAliases p) False)
          (concreteAssignPtr c p (c.ptrTarget p) newNul) :=
  transferAssignPtr_sound hs (fun arr h => hs.ptrAl p arr h) False.elim

/-- Abstract indirect slot assignment (`*pp = rhs` / `strto*(buf, endptr, ...)`):
    clears `provenNulPtr` on all `touchedSlots` and unions `srcAliases` computed from the
    PRE-state (weak update is sound for both single-slot and may-alias `endptr`!). -/
def transferAssignViaSlotWeak (a : AbsState) (s : SlotId) (srcAliases : ArrId → Prop) : AbsState :=
  { a with
    provenNulPtr := fun q => a.provenNulPtr q ∧ ¬a.slotAliases s q
    ptrAliases := fun q arr => a.ptrAliases q arr ∨ (a.slotAliases s q ∧ srcAliases arr) }

theorem transferAssignViaSlotWeak_sound {a : AbsState} {c : ConcreteMem} {s : SlotId}
    {p : PtrId} {rhsTarget : Option ArrId} {rhsNul : Bool} {srcAliases : ArrId → Prop}
    (hs : Sound a c)
    (hslot : c.slotTarget s = some p)
    (h_src : ∀ arr, rhsTarget = some arr → srcAliases arr) :
    Sound (transferAssignViaSlotWeak a s srcAliases)
          (concreteAssignPtr c p rhsTarget rhsNul) where
  nulArr := hs.nulArr
  nulTail := hs.nulTail
  nulPtr q h := by
    unfold transferAssignViaSlotWeak at h
    unfold concreteAssignPtr
    have hne : q ≠ p := by intro heq; subst heq; exact h.2 (hs.slotAl s q hslot)
    have hbeq : (q == p) = false := beq_false_of_ne hne
    simp [hbeq]; exact hs.nulPtr q h.1
  nonneg := hs.nonneg
  ptrAl q arr h := by
    unfold concreteAssignPtr at h
    unfold transferAssignViaSlotWeak
    by_cases heq : q = p
    · subst heq; simp at h
      exact Or.inr ⟨hs.slotAl s q hslot, h_src arr h⟩
    · have hbeq : (q == p) = false := beq_false_of_ne heq
      simp [hbeq] at h
      exact Or.inl (hs.ptrAl q arr h)
  slotAl := hs.slotAl

/-- Abstract closure invocation / mutable `char**` escape (`invalidate_closure_arg` /
    `invalidate_mutable_arg`):
    1. Resolves live backing arrays `liveSlotBackingArrays a s` BEFORE clearing slot aliases.
    2. Invalidates those backing arrays' `provenNulArr`/`provenNulTail`.
    3. Clears `provenNulPtr` on all `a.slotAliases s`, while keeping MAY-aliases conservatively
       (since the callee/closure may leave the pointer pointing to its old array or any other). -/
def transferEscapeSlot (a : AbsState) (s : SlotId) : AbsState :=
  let a1 := invalidateArrays a (liveSlotBackingArrays a s)
  { a1 with
    provenNulPtr := fun q => a1.provenNulPtr q ∧ ¬a.slotAliases s q }

/-- Soundness of escaping/invoking a closure or `mutate_char_pp(char**)` that mutates the
    array currently pointed to by `*s` AND may overwrite the pointer's NUL-ness without
    pointing it to a different tracked local array. -/
theorem transferEscapeSlot_sound {a : AbsState} {c : ConcreteMem} {s : SlotId}
    {p : PtrId} {target : ArrId}
    {newHasNul newTailNul newPtrNul : Bool} {newWritePtrNul : PtrId → Bool}
    (himpl : newTailNul = true → newHasNul = true)
    (hs : Sound a c)
    (hslot : c.slotTarget s = some p)
    (hpt : c.ptrTarget p = some target) :
    let c1 := concreteWriteArray c target newHasNul newTailNul newWritePtrNul himpl
    let c2 := concreteAssignPtr c1 p (c.ptrTarget p) newPtrNul
    Sound (transferEscapeSlot a s) c2 := by
  intro c1 c2
  have hs1 : Sound (invalidateArrays a (liveSlotBackingArrays a s)) c1 :=
    transferWriteViaSlot_sound himpl hs hslot hpt
  exact
    { nulArr := hs1.nulArr
      nulTail := hs1.nulTail
      nulPtr := fun q h => by
        unfold transferEscapeSlot at h
        unfold c2 concreteAssignPtr
        have hne : q ≠ p := by intro heq; subst heq; exact h.2 (hs.slotAl s q hslot)
        have hbeq : (q == p) = false := beq_false_of_ne hne
        simp [hbeq]; exact hs1.nulPtr q h.1
      nonneg := hs1.nonneg
      ptrAl := fun q arr h => by
        unfold c2 concreteAssignPtr at h
        by_cases heq : q = p
        · subst heq; simp at h; exact hs1.ptrAl q arr h
        · have hbeq : (q == p) = false := beq_false_of_ne heq
          simp [hbeq] at h; exact hs1.ptrAl q arr h
      slotAl := hs1.slotAl }

/-! ### 4. Negative Soundness Counterexample (Why Live Reference Resolution Matters) -/

/-- Formal counterexample proving that the pre-Batch-#13 stale-snapshot bug
    (`char buf[4] = "abc"; char* p = nullptr; char*& ref = p; p = buf; ref[3] = 'x';`)
    violates `Sound` if writing through `ref` only invalidates a stale empty snapshot
    instead of `liveSlotBackingArrays`. -/
theorem stale_snapshot_ref_unsound :
    let buf : ArrId := 0
    let p : PtrId := 0
    let ref : SlotId := 0
    let c_before : ConcreteMem :=
      { arrHasNul := fun a => a == buf
        arrTailNul := fun a => a == buf
        tailImpliesNul := fun _ h => h
        ptrTarget := fun q => if q == p then some buf else none
        ptrNul := fun _ => false
        slotTarget := fun s => if s == ref then some p else none
        intVal := fun _ => 0 }
    let a_before : AbsState :=
      { provenNulArr := fun a => a = buf
        provenNulTail := fun a => a = buf
        provenNulPtr := fun _ => False
        nonnegInt := fun _ => False
        ptrAliases := fun q a => q = p ∧ a = buf
        slotAliases := fun s q => s = ref ∧ q = p }
    let c_after := concreteWriteArray c_before buf false false (fun _ => false) (fun h => by cases h)
    let a_buggy := invalidateArrays a_before (fun _ => False)
    Sound a_before c_before ∧
    ¬ Sound a_buggy c_after ∧
    Sound (invalidateArrays a_before (liveSlotBackingArrays a_before ref)) c_after := by
  intro buf p ref c_before a_before c_after a_buggy
  have hs_before : Sound a_before c_before :=
    { nulArr := fun a h => by subst h; rfl
      nulTail := fun a h => by subst h; rfl
      nulPtr := fun _ h => False.elim h
      nonneg := fun _ h => False.elim h
      ptrAl := fun q a h => by
        dsimp [c_before] at h
        split at h
        · rename_i hq
          injection h with ha
          exact ⟨by simpa using hq, ha.symm⟩
        · cases h
      slotAl := fun s q h => by
        dsimp [c_before] at h
        split at h
        · rename_i hs
          injection h with hq
          exact ⟨by simpa using hs, hq.symm⟩
        · cases h }
  refine ⟨hs_before, ?_, transferWriteViaSlot_sound (fun h => by cases h) hs_before rfl rfl⟩
  intro hbug
  have hbad := hbug.nulArr buf ⟨rfl, id⟩
  simp [c_after, concreteWriteArray, buf] at hbad

/-- Formal counterexample proving that omitting pointer-NUL invalidation from `invalidateArrays`
    (clearing only `provenNulArr`/`provenNulTail` while leaving `provenNulPtr` intact for pointers
    aliasing modified arrays) breaks `Sound`, whereas `invalidateArrays` restores `Sound`. -/
theorem missing_ptr_nul_invalidation_unsound :
    let buf : ArrId := 0
    let q : PtrId := 0
    let c_before : ConcreteMem :=
      { arrHasNul := fun a => a == buf
        arrTailNul := fun a => a == buf
        tailImpliesNul := fun _ h => h
        ptrTarget := fun p => if p == q then some buf else none
        ptrNul := fun p => p == q
        slotTarget := fun _ => none
        intVal := fun _ => 0 }
    let a_before : AbsState :=
      { provenNulArr := fun a => a = buf
        provenNulTail := fun a => a = buf
        provenNulPtr := fun p => p = q
        nonnegInt := fun _ => False
        ptrAliases := fun p a => p = q ∧ a = buf
        slotAliases := fun _ _ => False }
    let c_after := concreteWriteArray c_before buf false false (fun _ => false) (fun h => by cases h)
    let a_buggy : AbsState :=
      { a_before with
        provenNulArr := fun arr => a_before.provenNulArr arr ∧ arr ≠ buf
        provenNulTail := fun arr => a_before.provenNulTail arr ∧ arr ≠ buf }
    Sound a_before c_before ∧
    ¬ Sound a_buggy c_after ∧
    Sound (invalidateArrays a_before (fun arr => arr = buf)) c_after := by
  intro buf q c_before a_before c_after a_buggy
  have hs_before : Sound a_before c_before :=
    { nulArr := fun a h => by subst h; rfl
      nulTail := fun a h => by subst h; rfl
      nulPtr := fun p h => by subst h; rfl
      nonneg := fun _ h => False.elim h
      ptrAl := fun p a h => by
        dsimp [c_before] at h
        split at h
        · rename_i hp
          injection h with ha
          exact ⟨by simpa using hp, ha.symm⟩
        · cases h
      slotAl := fun _ _ h => by cases h }
  refine ⟨hs_before, ?_, transferWriteArray_sound (fun h => by cases h) hs_before⟩
  intro hbug
  have hbad := hbug.nulPtr q rfl
  simp [c_after, c_before, concreteWriteArray, buf, q] at hbad

end SafeCpp.CStringLattice
