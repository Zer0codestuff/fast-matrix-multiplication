module

import all Lean.Util.CollectAxioms
import Lean

/-! v4.38 exhaustive audit of every declaration in the MMRank proof-library
closure. Load all private bodies in one environment (the same mechanism as
Lean's collect-axioms request), cache shared dependency traversals, and refuse
any unresolved dependency. No `ignore`, no `sorry`, no implicit Lake build. -/
open Lean

public def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let imports : Array Lean.Import := #[{ module := `MMRank.PublicTheorem }]
  let env ← Lean.importModules imports {} (level := .private) (loadExts := false)
  let env := env.setExporting false
  let mut names : Array Name := #[]
  let mut modules : Nat := 0
  for i in [:env.header.moduleNames.size] do
    unless (`MMRank).isPrefixOf env.header.moduleNames[i]! do continue
    modules := modules + 1
    for ci in env.header.moduleData[i]!.constants do
      if env.getModuleIdxFor? ci.name != some i then continue
      names := names.push ci.name
  unless modules == 194 do throw (IO.userError s!"Unexpected MMRank module count {modules}")
  if names.isEmpty then throw (IO.userError "No project declarations audited")
  let results := Lean.CollectAxioms.runM env do
    names.mapM Lean.CollectAxioms.collectAndGet
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (c, r) in names.zip results do
    unless r.unresolved.isEmpty do
      throw (IO.userError s!"Unresolved imported dependencies of {c}: {r.unresolved}")
    for ax in r.axioms do
      unless allowed.contains ax do
        throw (IO.userError s!"Disallowed axiom {ax} in {c}")
    if c == `MMRank.matrix_multiplication_length_ge_twenty_one ||
        c == `MMRank.ExactAlgorithm.length_bound_twenty_one then
      IO.println s!"{c}: {r.axioms}"
  IO.println s!"PASS: all {names.size} MMRank declarations in {modules} modules; only standard axioms; zero unresolved dependencies."
