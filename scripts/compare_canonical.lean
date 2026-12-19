import Lean

/-!
After building both files, run `lean --run scripts/compare_canonical.lean`
from the project root. Read the two modules independently because they
declare the same theorem. The private parts retain both proof bodies.
-/

open Lean

private def target := `CanonicalRingChallenge

private def readConstants (mod : String) : IO (Array ConstantInfo) := do
  let root : System.FilePath := ".lake/build/lib/lean"
  let file := root / s!"{mod}.olean"
  let parts ← readModuleDataParts #[file, OLeanLevel.server.adjustFileName file,
    OLeanLevel.private.adjustFileName file]
  let some (data, _) := parts.back? | throw <| IO.userError s!"Missing module data for {mod}"
  return data.constants

private def findTheorem (cs : Array ConstantInfo) (mod : String) : IO TheoremVal := do
  let some (.thmInfo thm) := cs.find? (·.name == target)
    | throw <| IO.userError s!"{mod} must declare {target} as a theorem."
  return thm

private def resolutionDefs (cs : Array ConstantInfo) : Array ConstantInfo :=
  cs.filter fun c => (`CanonicalResolution).isPrefixOf c.name && c.isDefinition

-- Anonymous instance binders receive fresh names containing the module name.
-- Compare the source verbatim as well as the elaborated terms up to alpha-equivalence.
private def statement (mod : String) : IO String := do
  let src ← IO.FS.readFile s!"{mod}.lean"
  let [_, body] := src.splitOn "namespace CanonicalResolution"
    | throw <| IO.userError s!"Expected one resolution namespace in {mod}."
  let [statement, _] := body.splitOn "R.FG := by"
    | throw <| IO.userError s!"Expected one theorem statement in {mod}."
  return statement

def main : IO Unit := do
  unless (← statement "CanonicalRingChallenge") == (← statement "CanonicalRingChallengeSolved") do
    throw <| IO.userError "The source statements differ."
  let challenge ← readConstants "CanonicalRingChallenge"
  let solved ← readConstants "CanonicalRingChallengeSolved"
  let a ← findTheorem challenge "CanonicalRingChallenge"
  let b ← findTheorem solved "CanonicalRingChallengeSolved"
  unless a.levelParams == b.levelParams && a.type == b.type do
    throw <| IO.userError s!"Universe parameters or theorem types differ for {target}."
  let defs := resolutionDefs challenge
  let copies := resolutionDefs solved
  unless defs.size > 0 && defs.size == copies.size do
    throw <| IO.userError s!"Expected matching CanonicalResolution definitions, found {defs.size} and {copies.size}."
  for c in defs do
    let some (.defnInfo d) := copies.find? (·.name == c.name)
      | throw <| IO.userError s!"Missing definition {c.name} in solution."
    let some val := c.value? | throw <| IO.userError s!"Missing value of {c.name}."
    unless c.levelParams == d.levelParams && c.type == d.type && val == d.value do
      throw <| IO.userError s!"Universe parameters, type or value differ for {c.name}."
  unless a.value.getUsedConstantsAsSet.contains `sorryAx do
    throw <| IO.userError s!"Expected a direct sorry in the challenge proof of {target}."
  for c in solved do
    if c.getUsedConstantsAsSet.contains `sorryAx then
      throw <| IO.userError s!"Unexpected direct sorry in the solution at {c.name}."
  IO.println s!"{target} has identical universe parameters and type in both modules."
  IO.println s!"All {defs.size} CanonicalResolution definitions agree. Only the challenge uses sorryAx directly."
