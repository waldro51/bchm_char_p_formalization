import Lean
import CanonicalRingChallengeSolved
import BCHM.Session2.ResolutionExternal

/-!
Run `lake build CanonicalRingChallenge CanonicalRingChallengeSolved`,
`lean --run scripts/compare_canonical.lean` and
`lake env lean -j1 scripts/audit_canonical.lean`.

Import full proof bodies to check the declaration graph independently of
the axiom summaries in the module interfaces. The external proposition is
compared by reflexivity. Its admitted proof must be unreachable.
-/

universe u

example : CanonicalResolution.LogResolutionFFiniteField.{u} =
    Desingularization.LogResolutionFFiniteField.{u} := rfl

#print axioms CanonicalRingChallenge

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let imports ← getEnv
  if imports.header.moduleNames.contains `CanonicalRingChallenge then
    throwError "The solution imported the challenge."
  let env := imports.checked.get
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut todo := #[`CanonicalRingChallenge]
  let mut seen : NameSet := {}
  let mut axioms := #[]
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if n == `Desingularization.logResolutionFFiniteField || n == `BCHM.theorem_1_2 then
      throwError "Unexpected dependency on {n}."
    let some c := env.find? n | throwError "Missing declaration {n}."
    if let .axiomInfo _ := c then
      unless allowed.contains n do throwError "Unexpected axiom {n}."
      axioms := axioms.push n
    for d in c.getUsedConstantsAsSet do
      if !seen.contains d then todo := todo.push d
  logInfo m!"Checked {seen.size} declarations. Axioms {axioms}."
