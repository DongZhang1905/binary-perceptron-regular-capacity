import RegularCapacity
import Lean.Util.CollectAxioms

/-! Inspect the transitive axiom dependencies of declarations from this project. -/
open Lean

run_cmd do
  let hdr := (← getEnv).header
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  let mut seen : Array Name := #[]
  for modName in hdr.moduleNames, md in hdr.moduleData do
    if !(`RegularCapacity).isPrefixOf modName then continue
    modules := modules + 1
    for decl in md.constants do
      if decl.isTheorem then checked := checked + 1
      for ax in ← collectAxioms decl.name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {decl.name}"
        unless seen.contains ax do seen := seen.push ax
  if checked == 0 then throwError "No project theorems found"
  logInfo m!"Checked {modules} project modules, including {checked} theorem declarations (counting generated declarations). The axiom dependencies are {seen}."
