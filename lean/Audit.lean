import RegularCapacity
import Lean.Util.CollectAxioms

/-! Check every declaration, reporting adapted SLT code separately. -/
open Lean

run_cmd do
  let hdr := (← getEnv).header
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  let mut vendorModules : Nat := 0
  let mut vendorTheorems : Nat := 0
  let mut seen : Array Name := #[]
  for modName in hdr.moduleNames, md in hdr.moduleData do
    if !(`RegularCapacity).isPrefixOf modName then continue
    let vendor := (`RegularCapacity.Vendor).isPrefixOf modName
    if vendor then vendorModules := vendorModules + 1
    else modules := modules + 1
    for decl in md.constants do
      if decl.isTheorem then
        if vendor then vendorTheorems := vendorTheorems + 1
        else checked := checked + 1
      for ax in ← collectAxioms decl.name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {decl.name}"
        unless seen.contains ax do seen := seen.push ax
  if checked == 0 then throwError "No project theorems found"
  if vendorTheorems == 0 then throwError "Missing SLT dependencies"
  logInfo m!"Checked {modules} project modules ({checked} theorem declarations) and {vendorModules} adapted SLT modules ({vendorTheorems} theorem declarations), including generated declarations. The axiom dependencies are {seen}."
