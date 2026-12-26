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

end SafeCpp.AsyncOwnership
