module
import all Lean.Util.CollectAxioms
import Lean

/-! Independent whole-declaration audit of the 38 rectangular-hyperplane
and strong-pointcap modules, loading private proof bodies and rejecting
any unresolved dependency or nonstandard transitive axiom. The pinned
Ivanov library is separately fully audited by its own receipt. -/
open Lean

public def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let expected : Array Name := #[`YangQuotient, `YangPhysical, `RectNormal, `RectRankOneNormal, `RectHyperplane, `RectNoProportional, `ShortRelations, `Offender, `LocalLine, `GlobalRowCap, `GenericTwoSource, `PivotFamily, `PolynomialDirections, `GenericMaskOpen, `EvalClassCap, `CommonDirection, `StationaryLift, `RankOnePairSlice, `RectConductorWindow, `StationaryRepresentative, `StationaryAnchors, `AnchorSelection, `AnchorDimension, `RectangleStationary, `RectangleEvalCaps, `SecondConductorProjective, `ProjectiveSymmetry, `ChainNodes, `AnchorCriticalGrowth, `AffinePhysicalPlane, `QuadraticTwoPlane, `SymmetricColumnBank, `ConductorPlaneGeometry, `NoQuadraticCertificate, `RegularPivot, `AdjacentPivotGeometry, `StrongPointcapCoordinate, `StrongPointcap]
  let imports : Array Lean.Import := expected.map (fun n => { module := n })
  let env ← Lean.importModules imports {} (level := .private) (loadExts := false)
  let env := env.setExporting false
  let mut names : Array Name := #[]
  let mut modules : Nat := 0
  for i in [:env.header.moduleNames.size] do
    unless expected.contains env.header.moduleNames[i]! do continue
    modules := modules + 1
    for ci in env.header.moduleData[i]!.constants do
      if env.getModuleIdxFor? ci.name != some i then continue
      names := names.push ci.name
  unless modules == expected.size do throw (IO.userError s!"Unexpected module count {modules}, expected {expected.size}")
  if names.isEmpty then throw (IO.userError "No project declarations audited")
  let results := Lean.CollectAxioms.runM env do
    names.mapM Lean.CollectAxioms.collectAndGet
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (c, r) in names.zip results do
    unless r.unresolved.isEmpty do throw (IO.userError s!"Unresolved imported dependencies of {c}: {r.unresolved}")
    for ax in r.axioms do
      unless allowed.contains ax do throw (IO.userError s!"Disallowed axiom {ax} in {c}")
    if c == `M3Native.strong_point3 || c == `M3Native.no_four_coordinate_labels || c == `M3Native.rect_hyperplane14 then
      IO.println s!"{c}: {r.axioms}"
  unless names.contains `M3Native.strong_point3 do throw (IO.userError "Final strong pointcap missing from audit")
  IO.println s!"PASS: all {names.size} declarations in {modules} modules; only standard axioms; zero unresolved dependencies."
