/-
Unbounded formal verification of safecpp's asynchronous ownership state machine
(`include/safecpp/async_ownership.h` and `tla/AsyncOwnership.tla`).

Unlike bounded TLC model checking (which explores small finite `MaxGen`/`MaxUsers`),
all theorems in this module hold for arbitrary unbounded generation counts,
arbitrary concurrent user lease counts, and arbitrary finite execution traces.
Zero external packages or axioms beyond Lean 4's core library are required.
-/

namespace SafeCpp.AsyncOwnership

inductive AsyncState where
  | Idle
  | Submitting
  | Submitted
  | CancelRequested
  | Completed
  deriving DecidableEq, Repr

def AsyncState.isInFlight : AsyncState → Bool
  | .Submitting => true
  | .Submitted => true
  | .CancelRequested => true
  | .Idle => false
  | .Completed => false

structure FaultConfig where
  allowPrematureRecycle : Bool := false
  allowCancelImmediateRecycle : Bool := false
  deriving DecidableEq, Repr

def safeConfig : FaultConfig := {}

structure SlotState where
  slotId : Nat
  state : AsyncState
  gen : Nat
  inFlight : Bool
  activeUsers : Nat
  closing : Bool
  completionObserved : Bool
  completedGen : Nat
  recycledUnsafe : Bool
  deriving DecidableEq, Repr

def init (slotId : Nat) : SlotState :=
  { slotId := slotId
    state := .Idle
    gen := 1
    inFlight := false
    activeUsers := 0
    closing := false
    completionObserved := false
    completedGen := 0
    recycledUnsafe := false }

inductive Action where
  | submitStart
  | submitSucceed
  | submitFail
  | requestCancel
  | cancelNoOp
  | deliverCompletion (evSlot evGen : Nat)
  | rejectCompletion (evSlot evGen : Nat)
  | acquireUser
  | releaseUser
  | requestClose
  | proveQuiescentAndRecycle (proofSlot proofGen : Nat)
  | rejectRecycle (proofSlot proofGen : Nat)
  | stutter
  deriving DecidableEq, Repr

/-- Executable transition function mirroring `safecpp::async_slot` and
    `tla/AsyncOwnership.tla` (with optional fault injection flags). -/
def stepExec (cfg : FaultConfig) (s : SlotState) : Action → Option SlotState
  | .submitStart =>
      if s.state == .Idle && !s.closing then
        some { s with
          state := .Submitting
          inFlight := true
          completionObserved := false }
      else
        none
  | .submitSucceed =>
      if s.state == .Submitting then
        some { s with state := .Submitted }
      else
        none
  | .submitFail =>
      if s.state == .Submitting then
        some { s with
          state := .Idle
          inFlight := false }
      else
        none
  | .requestCancel =>
      if s.state == .Submitted then
        if cfg.allowCancelImmediateRecycle then
          some { s with
            state := .Idle
            gen := s.gen + 1
            inFlight := true
            completionObserved := false
            recycledUnsafe := true }
        else
          some { s with state := .CancelRequested }
      else
        none
  | .cancelNoOp =>
      if s.state != .Submitted then
        some s
      else
        none
  | .deliverCompletion evSlot evGen =>
      if evSlot == s.slotId && evGen == s.gen && !s.completionObserved &&
         (s.state == .Submitted || s.state == .CancelRequested) then
        some { s with
          state := .Completed
          inFlight := false
          completionObserved := true
          completedGen := s.gen }
      else
        none
  | .rejectCompletion evSlot evGen =>
      if !(evSlot == s.slotId && evGen == s.gen && !s.completionObserved &&
           (s.state == .Submitted || s.state == .CancelRequested)) then
        some s
      else
        none
  | .acquireUser =>
      if !s.closing then
        some { s with activeUsers := s.activeUsers + 1 }
      else
        none
  | .releaseUser =>
      if s.activeUsers > 0 then
        some { s with activeUsers := s.activeUsers - 1 }
      else
        none
  | .requestClose =>
      some { s with
        closing := true
        state := if s.state == .Submitted then .CancelRequested else s.state }
  | .proveQuiescentAndRecycle proofSlot proofGen =>
      if cfg.allowPrematureRecycle then
        if proofSlot == s.slotId && proofGen == s.gen &&
           (s.state == .Submitted || s.state == .CancelRequested ||
            s.state == .Completed || s.state == .Idle) then
          some { s with
            state := .Idle
            gen := s.gen + 1
            closing := false
            completionObserved := false
            recycledUnsafe := s.recycledUnsafe || s.inFlight || (s.activeUsers > 0) }
        else
          none
      else
        if proofSlot == s.slotId && proofGen == s.gen &&
           !s.inFlight && s.activeUsers == 0 &&
           (s.state == .Idle || s.state == .Completed) then
          some { s with
            state := .Idle
            gen := s.gen + 1
            closing := false
            completionObserved := false }
        else
          none
  | .rejectRecycle proofSlot proofGen =>
      if !(proofSlot == s.slotId && proofGen == s.gen &&
           !s.inFlight && s.activeUsers == 0 &&
           (s.state == .Idle || s.state == .Completed)) then
        some s
      else
        none
  | .stutter =>
      some s

/-- Relational step semantics directly defined via `stepExec`. -/
def Step (cfg : FaultConfig) (s : SlotState) (a : Action) (s' : SlotState) : Prop :=
  stepExec cfg s a = some s'

inductive Reachable (cfg : FaultConfig) (s0 : SlotState) : SlotState → Prop where
  | refl : Reachable cfg s0 s0
  | step {s s' : SlotState} {a : Action} :
      Reachable cfg s0 s → Step cfg s a s' → Reachable cfg s0 s'

inductive ExecTrace (cfg : FaultConfig) : SlotState → List Action → SlotState → Prop where
  | nil {s : SlotState} : ExecTrace cfg s [] s
  | cons {s s₁ s₂ : SlotState} {a : Action} {as : List Action} :
      Step cfg s a s₁ → ExecTrace cfg s₁ as s₂ → ExecTrace cfg s (a :: as) s₂

theorem execTrace_reachable {cfg : FaultConfig} {s0 s : SlotState} {tr : List Action}
    (h : ExecTrace cfg s0 tr s) : Reachable cfg s0 s := by
  induction h with
  | nil => exact Reachable.refl
  | cons hstep _ ih =>
      have go : ∀ {x y z : SlotState},
          Reachable cfg x y → Reachable cfg y z → Reachable cfg x z := by
        intro x y z hxy hyz
        induction hyz with
        | refl => exact hxy
        | step _ hs ih2 => exact Reachable.step ih2 hs
      exact go (Reachable.step Reachable.refl hstep) ih

/-- Core unbounded safety invariant.
    Captures all TLC invariants (`TypeOK`, `NoUnsafeRecycle`, `InFlightMatchesState`,
    `NoDoubleCompletion`) plus representation refinement between C++'s boolean
    `completionObserved` and TLA+'s ghost `completedGen`. -/
structure Safety (s : SlotState) : Prop where
  genPos : 1 ≤ s.gen
  completedGenBound : s.completedGen ≤ s.gen
  inFlightMatchesState : s.inFlight = s.state.isInFlight
  noUnsafeRecycle : s.recycledUnsafe = false
  completedIffObserved : s.state = .Completed ↔ s.completionObserved = true
  observedIffCompletedGen : s.completionObserved = true ↔ s.completedGen = s.gen
  idleNotCompletedGen : s.state ≠ .Completed → s.completedGen < s.gen

theorem init_safety (slotId : Nat) : Safety (init slotId) where
  genPos := Nat.le_refl 1
  completedGenBound := Nat.zero_le 1
  inFlightMatchesState := rfl
  noUnsafeRecycle := rfl
  completedIffObserved := by simp [init]
  observedIffCompletedGen := by simp [init]
  idleNotCompletedGen := by simp [init]

theorem step_preserves_safety {s s' : SlotState} {a : Action}
    (hs : Safety s) (hstep : Step safeConfig s a s') : Safety s' := by
  cases a with
  | submitStart =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · rename_i hcond
        injection hstep with heq
        subst heq
        have hst : s.state = .Idle := by
          have := (Bool.and_eq_true _ _).mp hcond
          simpa using this.1
        have hlt : s.completedGen < s.gen := hs.idleNotCompletedGen (by simp [hst])
        refine
          { genPos := hs.genPos
            completedGenBound := hs.completedGenBound
            inFlightMatchesState := rfl
            noUnsafeRecycle := hs.noUnsafeRecycle
            completedIffObserved := by simp
            observedIffCompletedGen := by
              constructor
              · intro h; cases h
              · intro heq; simp at heq; omega
            idleNotCompletedGen := by intro _; exact hlt }
      · cases hstep
  | submitSucceed =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · rename_i hcond
        injection hstep with heq
        subst heq
        have hst : s.state = .Submitting := by simpa using hcond
        have hobs : s.completionObserved = false := by
          cases h : s.completionObserved
          · rfl
          · exfalso
            have hc := hs.completedIffObserved.mpr h
            rw [hst] at hc; cases hc
        have hlt : s.completedGen < s.gen := hs.idleNotCompletedGen (by simp [hst])
        have hinf : s.inFlight = true := by rw [hs.inFlightMatchesState, hst]; rfl
        refine
          { genPos := hs.genPos
            completedGenBound := hs.completedGenBound
            inFlightMatchesState := by simp [AsyncState.isInFlight, hinf]
            noUnsafeRecycle := hs.noUnsafeRecycle
            completedIffObserved := by simp [hobs]
            observedIffCompletedGen := hs.observedIffCompletedGen
            idleNotCompletedGen := by intro _; exact hlt }
      · cases hstep
  | submitFail =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · rename_i hcond
        injection hstep with heq
        subst heq
        have hst : s.state = .Submitting := by simpa using hcond
        have hobs : s.completionObserved = false := by
          cases h : s.completionObserved
          · rfl
          · exfalso
            have hc := hs.completedIffObserved.mpr h
            rw [hst] at hc; cases hc
        have hlt : s.completedGen < s.gen := hs.idleNotCompletedGen (by simp [hst])
        refine
          { genPos := hs.genPos
            completedGenBound := hs.completedGenBound
            inFlightMatchesState := rfl
            noUnsafeRecycle := hs.noUnsafeRecycle
            completedIffObserved := by simp [hobs]
            observedIffCompletedGen := hs.observedIffCompletedGen
            idleNotCompletedGen := by intro _; exact hlt }
      · cases hstep
  | requestCancel =>
      simp only [Step, stepExec, safeConfig] at hstep
      split at hstep
      · rename_i hcond
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        injection hstep with heq
        subst heq
        have hst : s.state = .Submitted := by simpa using hcond
        have hobs : s.completionObserved = false := by
          cases h : s.completionObserved
          · rfl
          · exfalso
            have hc := hs.completedIffObserved.mpr h
            rw [hst] at hc; cases hc
        have hlt : s.completedGen < s.gen := hs.idleNotCompletedGen (by simp [hst])
        have hinf : s.inFlight = true := by rw [hs.inFlightMatchesState, hst]; rfl
        refine
          { genPos := hs.genPos
            completedGenBound := hs.completedGenBound
            inFlightMatchesState := by simp [AsyncState.isInFlight, hinf]
            noUnsafeRecycle := hs.noUnsafeRecycle
            completedIffObserved := by simp [hobs]
            observedIffCompletedGen := hs.observedIffCompletedGen
            idleNotCompletedGen := by intro _; exact hlt }
      · cases hstep
  | cancelNoOp =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq; subst heq; exact hs
      · cases hstep
  | deliverCompletion evSlot evGen =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq
        subst heq
        refine
          { genPos := hs.genPos
            completedGenBound := Nat.le_refl s.gen
            inFlightMatchesState := rfl
            noUnsafeRecycle := hs.noUnsafeRecycle
            completedIffObserved := by simp
            observedIffCompletedGen := by simp
            idleNotCompletedGen := by intro h; exact absurd rfl h }
      · cases hstep
  | rejectCompletion evSlot evGen =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq; subst heq; exact hs
      · cases hstep
  | acquireUser =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq
        subst heq
        exact
          { genPos := hs.genPos
            completedGenBound := hs.completedGenBound
            inFlightMatchesState := hs.inFlightMatchesState
            noUnsafeRecycle := hs.noUnsafeRecycle
            completedIffObserved := hs.completedIffObserved
            observedIffCompletedGen := hs.observedIffCompletedGen
            idleNotCompletedGen := hs.idleNotCompletedGen }
      · cases hstep
  | releaseUser =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq
        subst heq
        exact
          { genPos := hs.genPos
            completedGenBound := hs.completedGenBound
            inFlightMatchesState := hs.inFlightMatchesState
            noUnsafeRecycle := hs.noUnsafeRecycle
            completedIffObserved := hs.completedIffObserved
            observedIffCompletedGen := hs.observedIffCompletedGen
            idleNotCompletedGen := hs.idleNotCompletedGen }
      · cases hstep
  | requestClose =>
      simp only [Step, stepExec] at hstep
      injection hstep with heq
      subst heq
      by_cases hsub : s.state = .Submitted
      · have hobs : s.completionObserved = false := by
          cases h : s.completionObserved
          · rfl
          · exfalso
            have hc := hs.completedIffObserved.mpr h
            rw [hsub] at hc; cases hc
        have hlt : s.completedGen < s.gen := hs.idleNotCompletedGen (by simp [hsub])
        have hinf : s.inFlight = true := by rw [hs.inFlightMatchesState, hsub]; rfl
        refine
          { genPos := hs.genPos
            completedGenBound := hs.completedGenBound
            inFlightMatchesState := by simp [hsub, AsyncState.isInFlight, hinf]
            noUnsafeRecycle := hs.noUnsafeRecycle
            completedIffObserved := by simp [hsub, hobs]
            observedIffCompletedGen := hs.observedIffCompletedGen
            idleNotCompletedGen := by intro _; exact hlt }
      · have hbeq : (s.state == .Submitted) = false := beq_false_of_ne hsub
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact
          { genPos := hs.genPos
            completedGenBound := hs.completedGenBound
            inFlightMatchesState := hs.inFlightMatchesState
            noUnsafeRecycle := hs.noUnsafeRecycle
            completedIffObserved := hs.completedIffObserved
            observedIffCompletedGen := hs.observedIffCompletedGen
            idleNotCompletedGen := hs.idleNotCompletedGen }
  | proveQuiescentAndRecycle proofSlot proofGen =>
      simp only [Step, stepExec, safeConfig, Bool.false_eq_true, ↓reduceIte] at hstep
      split at hstep
      · rename_i hcond
        injection hstep with heq
        subst heq
        have hnf : s.inFlight = false := by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          exact hcond.1.1.2
        have hgen : 1 ≤ s.gen + 1 := Nat.le_trans hs.genPos (Nat.le_succ s.gen)
        have hlt : s.completedGen < s.gen + 1 := Nat.lt_succ_of_le hs.completedGenBound
        refine
          { genPos := hgen
            completedGenBound := Nat.le_of_lt hlt
            inFlightMatchesState := by simp [AsyncState.isInFlight, hnf]
            noUnsafeRecycle := hs.noUnsafeRecycle
            completedIffObserved := by simp
            observedIffCompletedGen := by
              constructor
              · intro h; cases h
              · intro heq; simp at heq; omega
            idleNotCompletedGen := by intro _; exact hlt }
      · cases hstep
  | rejectRecycle proofSlot proofGen =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq; subst heq; exact hs
      · cases hstep
  | stutter =>
      simp only [Step, stepExec] at hstep
      injection hstep with heq; subst heq; exact hs

/-- Main unbounded safety theorem: every reachable state across arbitrary generations,
    concurrent user leases, and trace lengths satisfies `Safety`. -/
theorem reachable_safety {slotId : Nat} {s : SlotState}
    (h : Reachable safeConfig (init slotId) s) : Safety s := by
  induction h with
  | refl => exact init_safety slotId
  | step _ hstep ih => exact step_preserves_safety ih hstep

theorem reachable_no_unsafe_recycle {slotId : Nat} {s : SlotState}
    (h : Reachable safeConfig (init slotId) s) : s.recycledUnsafe = false :=
  (reachable_safety h).noUnsafeRecycle

theorem reachable_in_flight_matches_state {slotId : Nat} {s : SlotState}
    (h : Reachable safeConfig (init slotId) s) : s.inFlight = s.state.isInFlight :=
  (reachable_safety h).inFlightMatchesState

theorem reachable_completion_flag_refines_completed_gen {slotId : Nat} {s : SlotState}
    (h : Reachable safeConfig (init slotId) s) :
    s.completionObserved = true ↔ s.completedGen = s.gen :=
  (reachable_safety h).observedIffCompletedGen

theorem reachable_gen_pos {slotId : Nat} {s : SlotState}
    (h : Reachable safeConfig (init slotId) s) : 1 ≤ s.gen :=
  (reachable_safety h).genPos

theorem step_slot_id_preserved {s s' : SlotState} {a : Action}
    (hstep : Step safeConfig s a s') : s'.slotId = s.slotId := by
  cases a <;> simp only [Step, stepExec] at hstep <;>
    (try simp only [safeConfig, Bool.false_eq_true, ↓reduceIte] at hstep) <;>
    (try split at hstep) <;>
    (try (injection hstep with heq; subst heq; rfl)) <;>
    (try cases hstep)

theorem reachable_slot_id {slotId : Nat} {s : SlotState}
    (h : Reachable safeConfig (init slotId) s) : s.slotId = slotId := by
  induction h with
  | refl => rfl
  | step _ hstep ih => rw [step_slot_id_preserved hstep, ih]

theorem step_gen_monotone {s s' : SlotState} {a : Action}
    (hstep : Step safeConfig s a s') : s.gen ≤ s'.gen := by
  cases a <;> simp only [Step, stepExec] at hstep <;>
    (try simp only [safeConfig, Bool.false_eq_true, ↓reduceIte] at hstep) <;>
    (try split at hstep) <;>
    (try (injection hstep with heq; subst heq; (try dsimp); omega)) <;>
    (try cases hstep)

theorem recycle_strictly_bumps_gen {s s' : SlotState} {ps pg : Nat}
    (hstep : Step safeConfig s (.proveQuiescentAndRecycle ps pg) s') :
    s'.gen = s.gen + 1 := by
  simp only [Step, stepExec, safeConfig, Bool.false_eq_true, ↓reduceIte] at hstep
  split at hstep
  · injection hstep with heq; subst heq; rfl
  · cases hstep

theorem no_recycle_while_in_flight {s s' : SlotState} {ps pg : Nat}
    (hinf : s.inFlight = true) :
    ¬ Step safeConfig s (.proveQuiescentAndRecycle ps pg) s' := by
  intro hstep
  simp only [Step, stepExec, safeConfig, Bool.false_eq_true, ↓reduceIte, hinf] at hstep
  simp at hstep

theorem no_recycle_while_active_users {s s' : SlotState} {ps pg : Nat}
    (husers : s.activeUsers > 0) :
    ¬ Step safeConfig s (.proveQuiescentAndRecycle ps pg) s' := by
  intro hstep
  have hne : (s.activeUsers == 0) = false := beq_false_of_ne (Nat.ne_of_gt husers)
  simp only [Step, stepExec, safeConfig, Bool.false_eq_true, ↓reduceIte, hne] at hstep
  simp at hstep

theorem cancel_never_recycles {s s' : SlotState}
    (hstep : Step safeConfig s .requestCancel s') :
    s'.state = .CancelRequested ∧ s'.gen = s.gen ∧ s'.recycledUnsafe = s.recycledUnsafe := by
  simp only [Step, stepExec, safeConfig] at hstep
  split at hstep
  · simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    injection hstep with heq; subst heq; exact ⟨rfl, rfl, rfl⟩
  · cases hstep

theorem double_completion_impossible {s s' : SlotState} {es eg : Nat}
    (hobs : s.completionObserved = true) :
    ¬ Step safeConfig s (.deliverCompletion es eg) s' := by
  intro hstep
  simp only [Step, stepExec, hobs] at hstep
  simp at hstep

theorem stale_completion_rejected {s s' : SlotState} {es eg : Nat}
    (hne : eg ≠ s.gen) :
    ¬ Step safeConfig s (.deliverCompletion es eg) s' := by
  intro hstep
  have hbeq : (eg == s.gen) = false := beq_false_of_ne hne
  simp only [Step, stepExec, hbeq] at hstep
  simp at hstep

theorem cross_slot_completion_rejected {s s' : SlotState} {es eg : Nat}
    (hne : es ≠ s.slotId) :
    ¬ Step safeConfig s (.deliverCompletion es eg) s' := by
  intro hstep
  have hbeq : (es == s.slotId) = false := beq_false_of_ne hne
  simp only [Step, stepExec, hbeq] at hstep
  simp at hstep

theorem cross_slot_recycle_rejected {s s' : SlotState} {ps pg : Nat}
    (hne : ps ≠ s.slotId) :
    ¬ Step safeConfig s (.proveQuiescentAndRecycle ps pg) s' := by
  intro hstep
  have hbeq : (ps == s.slotId) = false := beq_false_of_ne hne
  simp only [Step, stepExec, safeConfig, Bool.false_eq_true, ↓reduceIte, hbeq] at hstep
  simp at hstep

theorem stale_recycle_rejected {s s' : SlotState} {ps pg : Nat}
    (hne : pg ≠ s.gen) :
    ¬ Step safeConfig s (.proveQuiescentAndRecycle ps pg) s' := by
  intro hstep
  have hbeq : (pg == s.gen) = false := beq_false_of_ne hne
  simp only [Step, stepExec, safeConfig, Bool.false_eq_true, ↓reduceIte, hbeq] at hstep
  simp at hstep

theorem close_blocks_submit {s s' : SlotState} (hcl : s.closing = true) :
    ¬ Step safeConfig s .submitStart s' := by
  intro hstep
  simp only [Step, stepExec, hcl] at hstep
  simp at hstep

theorem close_blocks_acquire {s s' : SlotState} (hcl : s.closing = true) :
    ¬ Step safeConfig s .acquireUser s' := by
  intro hstep
  simp only [Step, stepExec, hcl] at hstep
  simp at hstep

/-- Unbounded progress: any safe state can settle `inFlight` to `false` in at most
    1 backend step (`submitFail` from `Submitting`, `deliverCompletion` from
    `Submitted`/`CancelRequested`, or 0 steps if already settled). -/
theorem in_flight_settles_within_one_step {s : SlotState} (hs : Safety s) :
    ∃ tr s', tr.length ≤ 1 ∧ ExecTrace safeConfig s tr s' ∧ s'.inFlight = false ∧
      (s'.state = .Idle ∨ s'.state = .Completed) ∧ s'.activeUsers = s.activeUsers := by
  cases hst : s.state with
  | Idle =>
      have hnf : s.inFlight = false := by rw [hs.inFlightMatchesState, hst]; rfl
      exact ⟨[], s, Nat.zero_le 1, ExecTrace.nil, hnf, Or.inl hst, rfl⟩
  | Completed =>
      have hnf : s.inFlight = false := by rw [hs.inFlightMatchesState, hst]; rfl
      exact ⟨[], s, Nat.zero_le 1, ExecTrace.nil, hnf, Or.inr hst, rfl⟩
  | Submitting =>
      let s' : SlotState := { s with state := .Idle, inFlight := false }
      have hstep : Step safeConfig s .submitFail s' := by
        simp [Step, stepExec, hst, s']
      exact ⟨[.submitFail], s', Nat.le_refl 1, ExecTrace.cons hstep ExecTrace.nil,
             rfl, Or.inl rfl, rfl⟩
  | Submitted =>
      have hobs : s.completionObserved = false := by
        cases h : s.completionObserved
        · rfl
        · exfalso; have hc := hs.completedIffObserved.mpr h; rw [hst] at hc; cases hc
      let s' : SlotState :=
        { s with state := .Completed, inFlight := false, completionObserved := true,
                 completedGen := s.gen }
      have hstep : Step safeConfig s (.deliverCompletion s.slotId s.gen) s' := by
        simp [Step, stepExec, hst, hobs, s']
      exact ⟨[.deliverCompletion s.slotId s.gen], s', Nat.le_refl 1,
             ExecTrace.cons hstep ExecTrace.nil, rfl, Or.inr rfl, rfl⟩
  | CancelRequested =>
      have hobs : s.completionObserved = false := by
        cases h : s.completionObserved
        · rfl
        · exfalso; have hc := hs.completedIffObserved.mpr h; rw [hst] at hc; cases hc
      let s' : SlotState :=
        { s with state := .Completed, inFlight := false, completionObserved := true,
                 completedGen := s.gen }
      have hstep : Step safeConfig s (.deliverCompletion s.slotId s.gen) s' := by
        simp [Step, stepExec, hst, hobs, s']
      exact ⟨[.deliverCompletion s.slotId s.gen], s', Nat.le_refl 1,
             ExecTrace.cons hstep ExecTrace.nil, rfl, Or.inr rfl, rfl⟩

/-- Draining `n` active users takes exactly `n` `releaseUser` steps while preserving
    `inFlight` and `state`. -/
theorem drain_users : ∀ (n : Nat) (s : SlotState),
    s.activeUsers = n →
    ∃ tr s', tr.length = n ∧ ExecTrace safeConfig s tr s' ∧
      s'.activeUsers = 0 ∧ s'.inFlight = s.inFlight ∧ s'.state = s.state := by
  intro n
  induction n with
  | zero =>
      intro s hu
      exact ⟨[], s, rfl, ExecTrace.nil, hu, rfl, rfl⟩
  | succ k ih =>
      intro s hu
      let s1 : SlotState := { s with activeUsers := s.activeUsers - 1 }
      have hstep : Step safeConfig s .releaseUser s1 := by
        simp [Step, stepExec, hu, s1]
      have hu1 : s1.activeUsers = k := by simp [s1, hu]
      obtain ⟨tr, s', hlen, htr, hu', hinf', hst'⟩ := ih s1 hu1
      refine ⟨.releaseUser :: tr, s', by simp [hlen], ExecTrace.cons hstep htr,
              hu', hinf', hst'⟩

theorem execTrace_append {cfg : FaultConfig} {s0 s1 s2 : SlotState} {t1 t2 : List Action}
    (h1 : ExecTrace cfg s0 t1 s1) (h2 : ExecTrace cfg s1 t2 s2) :
    ExecTrace cfg s0 (t1 ++ t2) s2 := by
  induction h1 with
  | nil => exact h2
  | cons hs _ ih => exact ExecTrace.cons hs (ih h2)

/-- Unbounded quiescence reachability: from any safe state (for any `activeUsers : Nat`),
    a quiescent state where `try_prove_quiescent` + `try_recycle` succeeds is reachable
    in at most `s.activeUsers + 1` steps. -/
theorem reachable_can_reach_quiescent {s : SlotState} (hs : Safety s) :
    ∃ tr s', tr.length ≤ s.activeUsers + 1 ∧ ExecTrace safeConfig s tr s' ∧
      s'.inFlight = false ∧ s'.activeUsers = 0 ∧ (s'.state = .Idle ∨ s'.state = .Completed) := by
  obtain ⟨t1, s1, hlen1, htr1, hinf1, hst1, hu1⟩ := in_flight_settles_within_one_step hs
  obtain ⟨t2, s2, hlen2, htr2, hu2, hinf2, hst2⟩ := drain_users s.activeUsers s1 hu1
  refine ⟨t1 ++ t2, s2, ?_, execTrace_append htr1 htr2, ?_, hu2, ?_⟩
  · simp [List.length_append, hlen2]; omega
  · rw [hinf2, hinf1]
  · rw [hst2]; exact hst1

/-! ### Fault-injection negative theorems (proving our model catches injected bugs) -/

theorem fault_premature_recycle_breaks_safety (slotId : Nat) :
    let cfg : FaultConfig := { allowPrematureRecycle := true }
    ∃ s, Reachable cfg (init slotId) s ∧ s.recycledUnsafe = true := by
  intro cfg
  let s0 := init slotId
  let s1 := { s0 with state := .Submitting, inFlight := true, completionObserved := false }
  let s2 := { s1 with state := .Submitted }
  let s3 := { s2 with state := .Idle, gen := 2, closing := false,
                      completionObserved := false, recycledUnsafe := true }
  have h1 : Step cfg s0 .submitStart s1 := by simp [Step, stepExec, s0, init, s1]
  have h2 : Step cfg s1 .submitSucceed s2 := by simp [Step, stepExec, s1, s2]
  have h3 : Step cfg s2 (.proveQuiescentAndRecycle slotId 1) s3 := by
    simp [Step, stepExec, cfg, s0, init, s1, s2, s3]
  exact ⟨s3, Reachable.step (Reachable.step (Reachable.step Reachable.refl h1) h2) h3, rfl⟩

theorem fault_cancel_immediate_recycle_breaks_safety (slotId : Nat) :
    let cfg : FaultConfig := { allowCancelImmediateRecycle := true }
    ∃ s, Reachable cfg (init slotId) s ∧ s.recycledUnsafe = true := by
  intro cfg
  let s0 := init slotId
  let s1 := { s0 with state := .Submitting, inFlight := true, completionObserved := false }
  let s2 := { s1 with state := .Submitted }
  let s3 := { s2 with state := .Idle, gen := 2, inFlight := true,
                      completionObserved := false, recycledUnsafe := true }
  have h1 : Step cfg s0 .submitStart s1 := by simp [Step, stepExec, s0, init, s1]
  have h2 : Step cfg s1 .submitSucceed s2 := by simp [Step, stepExec, s1, s2]
  have h3 : Step cfg s2 .requestCancel s3 := by simp [Step, stepExec, cfg, s0, init, s1, s2, s3]
  exact ⟨s3, Reachable.step (Reachable.step (Reachable.step Reachable.refl h1) h2) h3, rfl⟩

/-! ### Kernel-proved executable trace validator for C++ runtime traces -/

/-- Observable fields emitted by `safecpp::async_slot` at each trace step. -/
structure ObservedState where
  slotId : Nat
  state : AsyncState
  gen : Nat
  inFlight : Bool
  activeUsers : Nat
  closing : Bool
  completionObserved : Bool
  deriving DecidableEq, Repr

def SlotState.observe (s : SlotState) : ObservedState :=
  { slotId := s.slotId
    state := s.state
    gen := s.gen
    inFlight := s.inFlight
    activeUsers := s.activeUsers
    closing := s.closing
    completionObserved := s.completionObserved }

structure TraceStep where
  action : Action
  observed : ObservedState
  deriving DecidableEq, Repr

/-- Validate a sequence of C++ `(action, observed)` transitions starting from `cur`. -/
def validateSteps (cur : SlotState) : List TraceStep → Bool
  | [] => true
  | step :: rest =>
      match stepExec safeConfig cur step.action with
      | none => false
      | some next => (next.observe == step.observed) && validateSteps next rest

/-- Validate a full C++ trace: initial observed state must match `init slotId`,
    and every recorded step must match `stepExec safeConfig`. -/
def validateTrace (slotId : Nat) (initial : ObservedState) (steps : List TraceStep) : Bool :=
  ((init slotId).observe == initial) && validateSteps (init slotId) steps

theorem validateSteps_sound : ∀ (steps : List TraceStep) (cur : SlotState),
    Reachable safeConfig (init cur.slotId) cur →
    validateSteps cur steps = true →
    ∀ st ∈ steps, ∃ s, Reachable safeConfig (init cur.slotId) s ∧ Safety s ∧ s.observe = st.observed := by
  intro steps
  induction steps with
  | nil =>
      intro cur _ _ st hmem
      cases hmem
  | cons hd tl ih =>
      intro cur hreach hval st hmem
      simp only [validateSteps] at hval
      cases hstep : stepExec safeConfig cur hd.action with
      | none =>
          rw [hstep] at hval; cases hval
      | some next =>
          rw [hstep] at hval
          have hpair : (next.observe == hd.observed) = true ∧ validateSteps next tl = true := by
            simpa [Bool.and_eq_true] using hval
          have hnext_reach : Reachable safeConfig (init cur.slotId) next :=
            Reachable.step hreach hstep
          have hslot : next.slotId = cur.slotId := step_slot_id_preserved hstep
          cases hmem with
          | head =>
              exact ⟨next, hnext_reach, reachable_safety hnext_reach, eq_of_beq hpair.1⟩
          | tail _ hmem_tl =>
              have hnext_reach' : Reachable safeConfig (init next.slotId) next := by
                rw [hslot]; exact hnext_reach
              obtain ⟨s, hs_reach, hs_safe, hs_obs⟩ := ih next hnext_reach' hpair.2 st hmem_tl
              rw [hslot] at hs_reach
              exact ⟨s, hs_reach, hs_safe, hs_obs⟩

/-- Kernel-proved soundness of the executable trace validator:
    every trace accepted by `validateTrace` corresponds to a valid `Reachable`
    execution of `safeConfig` where both the initial state and every post-step
    observed state satisfy unbounded `Safety`. -/
theorem validateTrace_sound {slotId : Nat} {initial : ObservedState} {steps : List TraceStep}
    (h : validateTrace slotId initial steps = true) :
    (init slotId).observe = initial ∧ Safety (init slotId) ∧
    ∀ st ∈ steps, ∃ s, Reachable safeConfig (init slotId) s ∧ Safety s ∧ s.observe = st.observed := by
  simp only [validateTrace, Bool.and_eq_true] at h
  have hinit_obs : (init slotId).observe = initial := eq_of_beq h.1
  have hsteps := validateSteps_sound steps (init slotId) Reachable.refl h.2
  exact ⟨hinit_obs, init_safety slotId, hsteps⟩

/-! ### Unbounded infinite-trace weak-fairness liveness (`Settles` & closing drain) -/

/-- Infinite execution behavior starting at `init slotId` under `safeConfig`.
    Includes stuttering steps via `Action.stutter`, matching TLA+'s `[][Next]_vars`. -/
structure ValidBehavior (tr : Nat → SlotState) (act : Nat → Action) (slotId : Nat) : Prop where
  initEq : tr 0 = init slotId
  stepAt : ∀ n, Step safeConfig (tr n) (act n) (tr (n + 1))

theorem validBehavior_reachable {tr : Nat → SlotState} {act : Nat → Action} {slotId : Nat}
    (hv : ValidBehavior tr act slotId) : ∀ n, Reachable safeConfig (init slotId) (tr n) := by
  intro n
  induction n with
  | zero => rw [hv.initEq]; exact Reachable.refl
  | succ k ih => exact Reachable.step ih (hv.stepAt k)

theorem validBehavior_safety {tr : Nat → SlotState} {act : Nat → Action} {slotId : Nat}
    (hv : ValidBehavior tr act slotId) (n : Nat) : Safety (tr n) :=
  reachable_safety (validBehavior_reachable hv n)

/-- Standard TLA+ weak fairness (`WF_vars`): if an action family remains continuously
    enabled from time `t` onward, some action in that family is eventually taken at `k ≥ t`. -/
def WeaklyFair (tr : Nat → SlotState) (act : Nat → Action)
    (enabled : SlotState → Prop) (taken : SlotState → Action → Prop) : Prop :=
  ∀ t, (∀ k, t ≤ k → enabled (tr k)) → ∃ k, t ≤ k ∧ taken (tr k) (act k)

/-- Infinite fair execution matching TLA+'s `Fairness`:
    - `WF_vars(SubmitSucceed) /\ WF_vars(SubmitFail)` (submitting eventually resolves)
    - `WF_vars(DeliverCompletion)` (submitted / cancel-requested eventually completes)
    - `WF_vars(ReleaseUser)` (held user leases are eventually released) -/
structure FairBehavior (tr : Nat → SlotState) (act : Nat → Action) (slotId : Nat) : Prop where
  valid : ValidBehavior tr act slotId
  wfSubmit :
    WeaklyFair tr act
      (fun s => s.state = .Submitting)
      (fun _ a => a = .submitSucceed ∨ a = .submitFail)
  wfDeliver :
    WeaklyFair tr act
      (fun s => s.state = .Submitted ∨ s.state = .CancelRequested)
      (fun s a => a = .deliverCompletion s.slotId s.gen)
  wfRelease :
    WeaklyFair tr act
      (fun s => s.activeUsers > 0)
      (fun _ a => a = .releaseUser)

/-- Once in `Submitted` or `CancelRequested`, a slot cannot transition back to `Submitting`
    without first leaving `inFlight = true`. -/
private theorem no_return_to_submitting_while_in_flight {s s' : SlotState} {a : Action}
    (hst : s.state = .Submitted ∨ s.state = .CancelRequested)
    (hstep : Step safeConfig s a s')
    (hinf' : s'.inFlight = true) :
    s'.state = .Submitted ∨ s'.state = .CancelRequested := by
  cases a with
  | submitStart =>
      simp only [Step, stepExec] at hstep
      rcases hst with h | h <;> simp [h] at hstep
  | submitSucceed =>
      simp only [Step, stepExec] at hstep
      rcases hst with h | h <;> simp [h] at hstep
  | submitFail =>
      simp only [Step, stepExec] at hstep
      rcases hst with h | h <;> simp [h] at hstep
  | requestCancel =>
      simp only [Step, stepExec, safeConfig] at hstep
      split at hstep
      · simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        injection hstep with heq; subst heq; exact Or.inr rfl
      · cases hstep
  | cancelNoOp =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq; subst heq; exact hst
      · cases hstep
  | deliverCompletion es eg =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq; subst heq; simp at hinf'
      · cases hstep
  | rejectCompletion es eg =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq; subst heq; exact hst
      · cases hstep
  | acquireUser =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq; subst heq; exact hst
      · cases hstep
  | releaseUser =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq; subst heq; exact hst
      · cases hstep
  | requestClose =>
      simp only [Step, stepExec] at hstep
      injection hstep with heq; subst heq
      by_cases hsub : s.state = .Submitted
      · simp [hsub]
      · have hbeq : (s.state == .Submitted) = false := beq_false_of_ne hsub
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact hst
  | proveQuiescentAndRecycle ps pg =>
      simp only [Step, stepExec, safeConfig, Bool.false_eq_true, ↓reduceIte] at hstep
      split at hstep
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
        rcases hcond.2 with h | h <;> rcases hst with hs | hs <;> rw [hs] at h <;> cases h
      · cases hstep
  | rejectRecycle ps pg =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq; subst heq; exact hst
      · cases hstep
  | stutter =>
      simp only [Step, stepExec] at hstep
      injection hstep with heq; subst heq; exact hst

/-- Unbounded TLA+ `Settles == [](in_flight => <>(~in_flight))` theorem:
    for ANY infinite weakly-fair execution (across arbitrary unbounded `gen` and
    `activeUsers`), whenever a slot is in flight at time `t`, it MUST eventually
    settle to `inFlight = false` at some `k ≥ t`. -/
theorem fair_behavior_settles {tr : Nat → SlotState} {act : Nat → Action} {slotId : Nat}
    (hfair : FairBehavior tr act slotId) :
    ∀ t, (tr t).inFlight = true → ∃ k, t ≤ k ∧ (tr k).inFlight = false := by
  intro t _
  apply Classical.byContradiction
  intro hnever
  have hall_inf : ∀ k, t ≤ k → (tr k).inFlight = true := by
    intro k hk
    cases h : (tr k).inFlight with
    | true => rfl
    | false => exact absurd ⟨k, hk, h⟩ hnever
  by_cases hall_sub : ∀ k, t ≤ k → (tr k).state = .Submitting
  · obtain ⟨k, hk, hact⟩ := hfair.wfSubmit t hall_sub
    have hstep := hfair.valid.stepAt k
    rcases hact with hok | hfail
    · rw [hok] at hstep
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq
        have hst1 : (tr (k + 1)).state = .Submitted := by rw [← heq]
        have hsub1 : (tr (k + 1)).state = .Submitting := hall_sub (k + 1) (Nat.le_succ_of_le hk)
        rw [hst1] at hsub1; cases hsub1
      · cases hstep
    · rw [hfail] at hstep
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq
        have hinf1 : (tr (k + 1)).inFlight = false := by rw [← heq]
        have hinf1' : (tr (k + 1)).inFlight = true := hall_inf (k + 1) (Nat.le_succ_of_le hk)
        rw [hinf1] at hinf1'; cases hinf1'
      · cases hstep
  · have hex_not_sub : ∃ t₁, t ≤ t₁ ∧ (tr t₁).state ≠ .Submitting := by
      apply Classical.byContradiction
      intro hnone
      apply hall_sub
      intro k hk
      apply Classical.byContradiction
      intro hne
      exact hnone ⟨k, hk, hne⟩
    obtain ⟨t₁, ht₁, hne_sub⟩ := hex_not_sub
    have hst₁ : (tr t₁).state = .Submitted ∨ (tr t₁).state = .CancelRequested := by
      have hinf₁ := hall_inf t₁ ht₁
      have hs₁ := validBehavior_safety hfair.valid t₁
      rw [hs₁.inFlightMatchesState] at hinf₁
      cases hst : (tr t₁).state with
      | Idle => simp [hst, AsyncState.isInFlight] at hinf₁
      | Submitting => exact absurd hst hne_sub
      | Submitted => exact Or.inl rfl
      | CancelRequested => exact Or.inr rfl
      | Completed => simp [hst, AsyncState.isInFlight] at hinf₁
    have hall_post : ∀ d, (tr (t₁ + d)).state = .Submitted ∨ (tr (t₁ + d)).state = .CancelRequested := by
      intro d
      induction d with
      | zero => exact hst₁
      | succ d ih =>
          have hinf' : (tr (t₁ + d + 1)).inFlight = true := hall_inf (t₁ + d + 1) (by omega)
          exact no_return_to_submitting_while_in_flight ih (hfair.valid.stepAt (t₁ + d)) hinf'
    have hall_en : ∀ k, t₁ ≤ k → (tr k).state = .Submitted ∨ (tr k).state = .CancelRequested := by
      intro k hk
      have hkeq : k = t₁ + (k - t₁) := by omega
      rw [hkeq]
      exact hall_post (k - t₁)
    obtain ⟨k, hk, hact⟩ := hfair.wfDeliver t₁ hall_en
    have hstep := hfair.valid.stepAt k
    rw [hact] at hstep
    simp only [Step, stepExec] at hstep
    split at hstep
    · injection hstep with heq
      have hinf1 : (tr (k + 1)).inFlight = false := by rw [← heq]
      have hinf1' : (tr (k + 1)).inFlight = true := hall_inf (k + 1) (by omega)
      rw [hinf1] at hinf1'; cases hinf1'
    · cases hstep

/-- While `closing = true`, `activeUsers` can never increase in a single step,
    and `releaseUser` strictly decreases it by 1. -/
private theorem step_users_nonincreasing_while_closing {s s' : SlotState} {a : Action}
    (hcl : s.closing = true) (hstep : Step safeConfig s a s') :
    s'.activeUsers ≤ s.activeUsers := by
  cases a <;> simp only [Step, stepExec] at hstep <;>
    (try simp only [safeConfig, Bool.false_eq_true, ↓reduceIte] at hstep) <;>
    (try simp only [hcl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep) <;>
    (try split at hstep) <;>
    (try (injection hstep with heq; subst heq; (try dsimp); omega)) <;>
    (try cases hstep)

/-- While `closing = true`, `closing` stays `true` unless the slot is recycled
    (which itself requires `inFlight = false ∧ activeUsers = 0`). -/
private theorem step_closing_persists_unless_quiescent {s s' : SlotState} {a : Action}
    (hcl : s.closing = true) (hstep : Step safeConfig s a s') :
    s'.closing = true ∨ (s.inFlight = false ∧ s.activeUsers = 0 ∧ (s.state = .Idle ∨ s.state = .Completed)) := by
  cases a with
  | proveQuiescentAndRecycle ps pg =>
      simp only [Step, stepExec, safeConfig, Bool.false_eq_true, ↓reduceIte] at hstep
      split at hstep
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hcond
        exact Or.inr ⟨hcond.1.1.2, hcond.1.2, hcond.2⟩
      · cases hstep
  | submitStart =>
      simp [Step, stepExec, hcl] at hstep
  | submitSucceed =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq; subst heq; exact Or.inl hcl
      · cases hstep
  | submitFail =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq; subst heq; exact Or.inl hcl
      · cases hstep
  | requestCancel =>
      simp only [Step, stepExec, safeConfig] at hstep
      split at hstep
      · simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        injection hstep with heq; subst heq; exact Or.inl hcl
      · cases hstep
  | cancelNoOp =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq; subst heq; exact Or.inl hcl
      · cases hstep
  | deliverCompletion es eg =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq; subst heq; exact Or.inl hcl
      · cases hstep
  | rejectCompletion es eg =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq; subst heq; exact Or.inl hcl
      · cases hstep
  | acquireUser =>
      simp [Step, stepExec, hcl] at hstep
  | releaseUser =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq; subst heq; exact Or.inl hcl
      · cases hstep
  | requestClose =>
      simp only [Step, stepExec] at hstep
      injection hstep with heq; subst heq; exact Or.inl rfl
  | rejectRecycle ps pg =>
      simp only [Step, stepExec] at hstep
      split at hstep
      · injection hstep with heq; subst heq; exact Or.inl hcl
      · cases hstep
  | stutter =>
      simp only [Step, stepExec] at hstep
      injection hstep with heq; subst heq; exact Or.inl hcl

/-- Unbounded closing quiescence theorem (stronger than `Settles`):
    in ANY infinite weakly-fair execution, once `closing = true` at time `t` (with ANY
    unbounded number of `activeUsers`), the slot MUST eventually reach a quiescent state
    (`inFlight = false ∧ activeUsers = 0 ∧ (state = .Idle ∨ state = .Completed)`). -/
theorem fair_closing_eventually_quiescent {tr : Nat → SlotState} {act : Nat → Action} {slotId : Nat}
    (hfair : FairBehavior tr act slotId) :
    ∀ t, (tr t).closing = true →
      ∃ k, t ≤ k ∧ (tr k).inFlight = false ∧ (tr k).activeUsers = 0 ∧
        ((tr k).state = .Idle ∨ (tr k).state = .Completed) := by
  -- Strong induction on the number of active users `u`.
  have drain : ∀ u t, (tr t).closing = true → (tr t).activeUsers ≤ u →
      ∃ k, t ≤ k ∧ (tr k).inFlight = false ∧ (tr k).activeUsers = 0 ∧
        ((tr k).state = .Idle ∨ (tr k).state = .Completed) := by
    intro u
    induction u with
    | zero =>
        intro t hcl hu0
        have hu_eq : (tr t).activeUsers = 0 := Nat.eq_zero_of_le_zero hu0
        by_cases hq_now : (tr t).inFlight = false
        · have hs := validBehavior_safety hfair.valid t
          have hst : (tr t).state = .Idle ∨ (tr t).state = .Completed := by
            rw [hs.inFlightMatchesState] at hq_now
            cases h : (tr t).state <;> simp [h, AsyncState.isInFlight] at hq_now ⊢
          exact ⟨t, Nat.le_refl t, hq_now, hu_eq, hst⟩
        · have hinf_t : (tr t).inFlight = true := by
            cases h : (tr t).inFlight <;> simp [h] at hq_now ⊢
          -- Either quiescence happens along the way or `closing` persists until `inFlight` settles.
          by_cases hex_q : ∃ k, t ≤ k ∧ (tr k).inFlight = false ∧ (tr k).activeUsers = 0 ∧
              ((tr k).state = .Idle ∨ (tr k).state = .Completed)
          · exact hex_q
          · exfalso
            have hcl_all : ∀ d, (tr (t + d)).closing = true ∧ (tr (t + d)).activeUsers = 0 := by
              intro d
              induction d with
              | zero => exact ⟨hcl, hu_eq⟩
              | succ d ih =>
                  have hstep := hfair.valid.stepAt (t + d)
                  have hle := step_users_nonincreasing_while_closing ih.1 hstep
                  have hu' : (tr (t + d + 1)).activeUsers = 0 := by omega
                  rcases step_closing_persists_unless_quiescent ih.1 hstep with hcl' | hq
                  · exact ⟨hcl', hu'⟩
                  · exact absurd ⟨t + d, by omega, hq.1, hq.2.1, hq.2.2⟩ hex_q
            obtain ⟨k, hk, hinf_k⟩ := fair_behavior_settles hfair t hinf_t
            have hkeq : k = t + (k - t) := by omega
            have hcu := hcl_all (k - t)
            rw [← hkeq] at hcu
            have hs_k := validBehavior_safety hfair.valid k
            have hst_k : (tr k).state = .Idle ∨ (tr k).state = .Completed := by
              rw [hs_k.inFlightMatchesState] at hinf_k
              cases h : (tr k).state <;> simp [h, AsyncState.isInFlight] at hinf_k ⊢
            exact hex_q ⟨k, hk, hinf_k, hcu.2, hst_k⟩
    | succ m ih =>
        intro t hcl hu_le
        by_cases hle_m : (tr t).activeUsers ≤ m
        · exact ih t hcl hle_m
        · by_cases hex_q : ∃ k, t ≤ k ∧ (tr k).inFlight = false ∧ (tr k).activeUsers = 0 ∧
              ((tr k).state = .Idle ∨ (tr k).state = .Completed)
          · exact hex_q
          · have hcl_all : ∀ d, (tr (t + d)).closing = true ∧ (tr (t + d)).activeUsers ≤ m + 1 := by
              intro d
              induction d with
              | zero => exact ⟨hcl, hu_le⟩
              | succ d ihd =>
                  have hstep := hfair.valid.stepAt (t + d)
                  have hle := step_users_nonincreasing_while_closing ihd.1 hstep
                  rcases step_closing_persists_unless_quiescent ihd.1 hstep with hcl' | hq
                  · exact ⟨hcl', Nat.le_trans hle ihd.2⟩
                  · exact absurd ⟨t + d, by omega, hq.1, hq.2.1, hq.2.2⟩ hex_q
            by_cases hall_pos : ∀ k, t ≤ k → (tr k).activeUsers > 0
            · obtain ⟨k, hk, hact⟩ := hfair.wfRelease t hall_pos
              have hstep := hfair.valid.stepAt k
              rw [hact] at hstep
              simp only [Step, stepExec] at hstep
              split at hstep
              · injection hstep with heq
                have hkeq : k = t + (k - t) := by omega
                have hcu_k := hcl_all (k - t)
                rw [← hkeq] at hcu_k
                have hcu_next := hcl_all (k - t + 1)
                have hk1eq : t + (k - t + 1) = k + 1 := by omega
                rw [hk1eq] at hcu_next
                have hdec : (tr (k + 1)).activeUsers ≤ m := by
                  have : (tr (k + 1)).activeUsers = (tr k).activeUsers - 1 := by rw [← heq]
                  omega
                obtain ⟨k2, hk2, hinf2, hu2, hst2⟩ := ih (k + 1) hcu_next.1 hdec
                exact ⟨k2, by omega, hinf2, hu2, hst2⟩
              · cases hstep
            · have hex_zero : ∃ k, t ≤ k ∧ (tr k).activeUsers = 0 := by
                apply Classical.byContradiction
                intro hnone
                apply hall_pos
                intro k hk
                cases hu : (tr k).activeUsers with
                | zero => exact absurd ⟨k, hk, hu⟩ hnone
                | succ _ => exact Nat.zero_lt_succ _
              obtain ⟨k, hk, huz⟩ := hex_zero
              have hkeq : k = t + (k - t) := by omega
              have hcu_k := hcl_all (k - t)
              rw [← hkeq] at hcu_k
              obtain ⟨k2, hk2, hinf2, hu2, hst2⟩ := ih k hcu_k.1 (by omega)
              exact ⟨k2, by omega, hinf2, hu2, hst2⟩
  intro t hcl
  exact drain (tr t).activeUsers t hcl (Nat.le_refl _)

/-! ### Native Lean 4 bounded BFS model checker (zero-JVM counterexample finder) -/

/-- Enumerate candidate actions enabled within bounded `(maxGen, maxUsers)` exploration. -/
def candidateActions (s : SlotState) (maxGen maxUsers : Nat) : List Action :=
  let base : List Action :=
    [ .submitStart
    , .submitSucceed
    , .submitFail
    , .requestCancel
    , .cancelNoOp
    , .deliverCompletion s.slotId s.gen
    , .releaseUser
    , .requestClose ]
  let withAcquire := if s.activeUsers < maxUsers then .acquireUser :: base else base
  if s.gen < maxGen then .proveQuiescentAndRecycle s.slotId s.gen :: withAcquire else withAcquire

def statePassesSafetyBool (s : SlotState) : Bool :=
  !s.recycledUnsafe &&
  (s.inFlight == s.state.isInFlight) &&
  (s.gen ≥ 1) &&
  (s.completedGen ≤ s.gen) &&
  ((s.state == .Completed) == s.completionObserved) &&
  (s.completionObserved == (s.completedGen == s.gen))

inductive BfsResult where
  | exhausted (visitedCount : Nat)
  | counterexample (trace : List Action)
  | fuelExhausted (visitedCount : Nat)
  deriving DecidableEq, Repr

/-- Breadth-first explicit-state safety explorer (returning the shortest counterexample path
    if any reachable state within `(maxGen, maxUsers)` violates `statePassesSafetyBool`,
    `exhausted visitedCount` only when the full bounded state space is exhausted, and
    `fuelExhausted` fail-closed if the step budget runs out). -/
def bfsCheckSafety (cfg : FaultConfig) (slotId maxGen maxUsers fuel : Nat) : BfsResult :=
  let s0 := init slotId
  let rec loop : Nat → List (SlotState × List Action) → List SlotState → BfsResult
    | _, [], visited => .exhausted visited.length
    | 0, _ :: _, visited => .fuelExhausted visited.length
    | fuel' + 1, (cur, path) :: rest, visited =>
        if !statePassesSafetyBool cur then
          .counterexample path.reverse
        else
          let nextStates :=
            (candidateActions cur maxGen maxUsers).filterMap fun a =>
              match stepExec cfg cur a with
              | none => none
              | some nxt =>
                  if visited.contains nxt then none else some (nxt, a :: path)
          let visited' := nextStates.foldl (fun acc p => p.1 :: acc) visited
          loop fuel' (rest ++ nextStates) visited'
  loop fuel [(s0, [])] [s0]

end SafeCpp.AsyncOwnership
