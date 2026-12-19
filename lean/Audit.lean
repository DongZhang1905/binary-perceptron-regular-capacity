import RegularCapacity
import Lean.Util.CollectAxioms

/-! Check every declaration, including the imported probability libraries. -/
open Lean

run_cmd do
  let hdr := (← getEnv).header
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  let mut vendorModules : Nat := 0
  let mut vendorTheorems : Nat := 0
  let mut stochasticModules : Nat := 0
  let mut stochasticTheorems : Nat := 0
  let mut seen : Array Name := #[]
  for modName in hdr.moduleNames, md in hdr.moduleData do
    let stochastic := (`BrownianMotion).isPrefixOf modName || (`MathFin).isPrefixOf modName
    if !(`RegularCapacity).isPrefixOf modName && !stochastic then continue
    let vendor := (`RegularCapacity.Vendor).isPrefixOf modName
    if stochastic then stochasticModules := stochasticModules + 1
    else if vendor then vendorModules := vendorModules + 1
    else modules := modules + 1
    for decl in md.constants do
      if decl.isTheorem then
        if stochastic then stochasticTheorems := stochasticTheorems + 1
        else if vendor then vendorTheorems := vendorTheorems + 1
        else checked := checked + 1
      for ax in ← collectAxioms decl.name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {decl.name}"
        unless seen.contains ax do seen := seen.push ax
  if checked == 0 then throwError "No project theorems found"
  if vendorTheorems == 0 then throwError "Missing SLT dependencies"
  if stochasticTheorems == 0 then throwError "Missing BrownianMotion or MathFin dependencies"
  logInfo m!"Checked {modules} project modules ({checked} theorem declarations), {vendorModules} adapted SLT modules ({vendorTheorems} theorem declarations), and {stochasticModules} BrownianMotion and MathFin modules ({stochasticTheorems} theorem declarations), including generated declarations. The axiom dependencies are {seen}."
