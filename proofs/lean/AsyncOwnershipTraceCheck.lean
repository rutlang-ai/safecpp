import AsyncOwnership

open SafeCpp.AsyncOwnership

private def parseState : String → Except String AsyncState
  | "Idle" => .ok .Idle
  | "Submitting" => .ok .Submitting
  | "Submitted" => .ok .Submitted
  | "CancelRequested" => .ok .CancelRequested
  | "Completed" => .ok .Completed
  | s => .error s!"unknown AsyncState '{s}'"

private def parseBool : String → Except String Bool
  | "true" | "1" | "TRUE" => .ok true
  | "false" | "0" | "FALSE" => .ok false
  | s => .error s!"invalid Bool '{s}'"

private def parseNat (field : String) (raw : String) : Except String Nat :=
  match raw.toNat? with
  | some n => .ok n
  | none => .error s!"invalid Nat for {field}: '{raw}'"

private def parseAction (name : String) (arg0 arg1 : String) : Except String Action :=
  match name with
  | "SubmitStart" => .ok .submitStart
  | "SubmitSucceed" => .ok .submitSucceed
  | "SubmitFail" => .ok .submitFail
  | "RequestCancel" => .ok .requestCancel
  | "CancelNoOp" | "CancelAfterComplete" => .ok .cancelNoOp
  | "DeliverCompletion" => do
      let s ← parseNat "evSlot" arg0
      let g ← parseNat "evGen" arg1
      .ok (.deliverCompletion s g)
  | "RejectCompletion" => do
      let s ← parseNat "evSlot" arg0
      let g ← parseNat "evGen" arg1
      .ok (.rejectCompletion s g)
  | "AcquireUser" => .ok .acquireUser
  | "ReleaseUser" => .ok .releaseUser
  | "RequestClose" => .ok .requestClose
  | "ProveQuiescentAndRecycle" => do
      let s ← parseNat "proofSlot" arg0
      let g ← parseNat "proofGen" arg1
      .ok (.proveQuiescentAndRecycle s g)
  | "RejectRecycle" => do
      let s ← parseNat "proofSlot" arg0
      let g ← parseNat "proofGen" arg1
      .ok (.rejectRecycle s g)
  | "Stutter" | "SettledStutter" => .ok .stutter
  | other => .error s!"unknown action '{other}'"

private def parseObserved (cols : List String) : Except String ObservedState :=
  match cols with
  | [slotS, stateS, genS, inFlightS, usersS, closingS, compObsS] => do
      let slotId ← parseNat "slotId" slotS
      let state ← parseState stateS
      let gen ← parseNat "gen" genS
      let inFlight ← parseBool inFlightS
      let activeUsers ← parseNat "activeUsers" usersS
      let closing ← parseBool closingS
      let completionObserved ← parseBool compObsS
      .ok { slotId, state, gen, inFlight, activeUsers, closing, completionObserved }
  | _ => .error s!"expected 7 state columns, got {cols.length}"

/-- Parse a TSV trace file:
    Each non-empty, non-comment line has 10 tab-separated columns:
      action  arg0  arg1  slot_id  state  gen  in_flight  active_users  closing  completion_observed
    The first data line must have action == "Init". -/
private def parseTraceFile (content : String) :
    Except String (Nat × ObservedState × List TraceStep) := do
  let rawLines : List String :=
    content.splitOn "\n"
      |>.map (fun l => l.trimAscii.toString)
      |>.filter (fun l => !l.isEmpty && !l.startsWith "#")
  match rawLines with
  | [] => .error "empty trace file"
  | first :: rest =>
      let cols := first.splitOn "\t"
      match cols with
      | "Init" :: _ :: _ :: stateCols =>
          let initObs ← parseObserved stateCols
          let mut steps : List TraceStep := []
          let mut lineNo : Nat := 2
          for line in rest do
            let rcols := line.splitOn "\t"
            match rcols with
            | actName :: arg0 :: arg1 :: rStateCols =>
                let act ←
                  match parseAction actName arg0 arg1 with
                  | .ok a => .ok a
                  | .error e => .error s!"record {lineNo}: {e}"
                let obs ←
                  match parseObserved rStateCols with
                  | .ok o => .ok o
                  | .error e => .error s!"record {lineNo}: {e}"
                steps := steps ++ [{ action := act, observed := obs }]
            | _ =>
                throw s!"record {lineNo}: expected 10 tab-separated columns, got {rcols.length}"
            lineNo := lineNo + 1
          .ok (initObs.slotId, initObs, steps)
      | _ => .error "first trace record must be 'Init' with 10 tab-separated columns"

private def diagnoseFailure (slotId : Nat) (initial : ObservedState)
    (steps : List TraceStep) : String :=
  if (init slotId).observe != initial then
    s!"initial state mismatch: expected {repr (init slotId).observe}, got {repr initial}"
  else
    let rec walk (idx : Nat) (cur : SlotState) : List TraceStep → String
      | [] => "unknown mismatch"
      | st :: rest =>
          match stepExec safeConfig cur st.action with
          | none =>
              s!"step {idx}: action {repr st.action} is illegal from state {repr cur.observe}"
          | some next =>
              if next.observe != st.observed then
                s!"step {idx}: post-state mismatch after {repr st.action}: expected {repr next.observe}, got {repr st.observed}"
              else
                walk (idx + 1) next rest
    walk 1 (init slotId) steps

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: async_ownership_trace_check [--self-check-bfs] <trace.tsv>..."
    return 2
  for arg in args do
    if arg == "--self-check-bfs" then
      match bfsCheckSafety safeConfig 1 3 2 5000 with
      | .counterexample cex =>
          IO.eprintln s!"FAIL bfs(safe): unexpected counterexample {repr cex}"
          return 1
      | .fuelExhausted n =>
          IO.eprintln s!"FAIL bfs(safe): fuel exhausted after {n} states"
          return 1
      | .exhausted n =>
          IO.println s!"PASS bfs(safe): 0 violations across {n} explored states (MaxGen=3, MaxUsers=2)"
      match bfsCheckSafety { allowPrematureRecycle := true } 1 2 1 1000 with
      | .counterexample cex =>
          IO.println s!"PASS bfs(fault_premature_recycle): counterexample found in {cex.length} steps: {repr cex}"
      | .exhausted n =>
          IO.eprintln s!"FAIL bfs(fault_premature_recycle): exhausted {n} states without finding expected counterexample"
          return 1
      | .fuelExhausted n =>
          IO.eprintln s!"FAIL bfs(fault_premature_recycle): fuel exhausted after {n} states"
          return 1
      match bfsCheckSafety { allowCancelImmediateRecycle := true } 1 2 1 1000 with
      | .counterexample cex =>
          IO.println s!"PASS bfs(fault_cancel_immediate_recycle): counterexample found in {cex.length} steps: {repr cex}"
      | .exhausted n =>
          IO.eprintln s!"FAIL bfs(fault_cancel_immediate_recycle): exhausted {n} states without finding expected counterexample"
          return 1
      | .fuelExhausted n =>
          IO.eprintln s!"FAIL bfs(fault_cancel_immediate_recycle): fuel exhausted after {n} states"
          return 1
    else
      let content ← IO.FS.readFile arg
      match parseTraceFile content with
      | .error err =>
          IO.eprintln s!"FAIL {arg}: parse error: {err}"
          return 1
      | .ok (slotId, initial, steps) =>
          if validateTrace slotId initial steps then
            IO.println s!"PASS {arg}: {steps.length} steps verified (slot_id={slotId})"
          else
            let detail := diagnoseFailure slotId initial steps
            IO.eprintln s!"FAIL {arg}: {detail}"
            return 1
  return 0
