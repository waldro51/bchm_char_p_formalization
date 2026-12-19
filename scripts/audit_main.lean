import Lean
import Main

/-!
Run `lake env lean -j1 scripts/audit_main.lean` after `lake build`.
Import full proof bodies so this check can traverse the main theorem
across module boundaries and locate every direct reference to sorryAx.
-/

#print axioms BCHM.theorem_1_2

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).checked.get
  let mut todo := #[`BCHM.theorem_1_2]
  let mut seen : NameSet := {}
  let mut uses := #[]
  let mut axioms := #[]
  let mut missing := #[]
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | do
      missing := missing.push n
      continue
    if let .axiomInfo _ := c then axioms := axioms.push n
    let refs := c.getUsedConstantsAsSet
    if refs.contains `sorryAx then uses := uses.push n
    for d in refs do
      if !seen.contains d then todo := todo.push d
  logInfo m!"Reached {seen.size} declarations. Missing {missing.size}. Axioms {axioms.size}. Direct uses of sorryAx {uses.size}."
  logInfo m!"Axioms {axioms.take 10}. Direct uses {uses.take 10}. Missing {missing.take 5}."
  unless missing.isEmpty && uses == #[`Desingularization.logResolutionFFiniteField] do
    throwError "Incomplete traversal or unexpected admission."
  let allowed := #[`propext, `Classical.choice, `Quot.sound, `sorryAx]
  unless axioms.all allowed.contains do
    throwError "Unexpected axiom in the main theorem."
