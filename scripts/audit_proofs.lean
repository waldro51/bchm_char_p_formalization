import Lean

/-!
After a successful `lake build`, run `lean --run scripts/audit_proofs.lean`
from the project root with the same Lean toolchain. Check every project
module, including those outside the import closure of Main. The private
module data contains the proofs hidden by the public module interface.

This checks direct uses of sorryAx and new axioms in BCHM and Main, and
traces project dependencies from the main theorem to the resolution input.
Use `#print axioms BCHM.theorem_1_2` as well for external dependencies.
-/

open Lean

private def resolution := `Desingularization.logResolutionFFiniteField
private def target := `BCHM.theorem_1_2

def main : IO Unit := do
  let root : System.FilePath := "BCHM"
  let build : System.FilePath := ".lake/build/lib/lean"
  let sources := ((← root.walkDir).filter (·.extension == some "lean")).push "Main.lean"
  let mut declarations := 0
  let mut admissions := #[]
  let mut deps : Std.HashMap Name (Array Name) := {}
  for src in sources do
    let file := build / src.withExtension "olean"
    let parts ← readModuleDataParts #[file, OLeanLevel.server.adjustFileName file,
      OLeanLevel.private.adjustFileName file]
    let some (data, _) := parts.back? | throw <| IO.userError s!"Missing module data for {src}"
    for c in data.constants do
      declarations := declarations + 1
      if let .axiomInfo _ := c then
        throw <| IO.userError s!"{src} declares axiom {c.name}"
      let names := c.getUsedConstantsAsSet
      if names.contains `sorryAx then
        IO.println s!"{src} uses sorryAx directly in {c.name}"
        admissions := admissions.push c.name
      deps := deps.insert c.name names.toArray
  IO.println s!"Checked {declarations} declarations in {sources.size} modules."
  unless admissions == #[resolution] do
    throw <| IO.userError s!"Expected exactly one use of sorryAx in {resolution}, found {admissions}"
  let mut todo := #[target]
  let mut seen : NameSet := {}
  while let some name := todo.back? do
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    if let some names := deps[name]? then todo := todo ++ names
  unless seen.contains resolution do
    throw <| IO.userError s!"No dependency from {target} to {resolution} found."
  IO.println s!"{target} depends on {resolution}."
