import StrongListColoring

/- Start from the complete module tables to include private and generated names. -/
open Lean in
run_cmd
  let env ← getEnv
  let mut roots : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`StrongListColoring).isPrefixOf mod then
      roots := roots ++ data.constNames
  if roots.isEmpty then throwError "No project declarations found"
  let mut work := roots
  let mut seen : NameSet := {}
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throwError m!"Missing declaration {n}"
    if let .axiomInfo _ := info then
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains n do
        throwError m!"Unexpected axiom {n}"
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then work := work.push dep
  logInfo m!"Audited {roots.size} project declarations and their transitive dependencies."

#print axioms StrongListColoring.gridWeights
#print axioms StrongListColoring.combinatorialNullstellensatz
#print axioms StrongListColoring.alonTarsiIdentity
#print axioms StrongListColoring.alonTarsiOrientation
#print axioms StrongListColoring.descendCoefficient
#print axioms StrongListColoring.consequences
#print axioms StrongListColoring.omega_power
#print axioms StrongListColoring.filtration
#print axioms StrongListColoring.polynomialInverse
#print axioms StrongListColoring.removeEdge
#print axioms StrongListColoring.graphProduct_survives
#print axioms StrongListColoring.swap_difference
#print axioms StrongListColoring.perm_difference
#print axioms StrongListColoring.alt_ne_zero
#print axioms StrongListColoring.vandermonde_expansion
#print axioms StrongListColoring.central_identity
#print axioms StrongListColoring.cliqueCoefficient
#print axioms StrongListColoring.padPairs
#print axioms StrongListColoring.paddedCoefficient
#print axioms StrongListColoring.clique_dvd
#print axioms StrongListColoring.primeOreCoefficient
#print axioms StrongListColoring.primeOre
#print axioms StrongListColoring.nextPrime
#print axioms StrongListColoring.strongTwoDelta
#print axioms StrongListColoring.leastPrimeAbove_spec
#print axioms StrongListColoring.leastPrimeBound
#print axioms StrongListColoring.cyclicLinearIndependent
#print axioms StrongListColoring.factorization
#print axioms StrongListColoring.pairing_factorization
#print axioms StrongListColoring.projection_sign
#print axioms StrongListColoring.projection_cliques
#print axioms StrongListColoring.clique_factorization
#print axioms StrongListColoring.dualMultigraph
#print axioms StrongListColoring.doubleCopyCentral
#print axioms StrongListColoring.primeOreViaDual
#print axioms StrongListColoring.leftInverse
#print axioms StrongListColoring.pairing_symmetry
#print axioms StrongListColoring.pairing_nondegenerate

#check StrongListColoring.primeOreCoefficient
#check StrongListColoring.primeOre
#check StrongListColoring.primeOreViaDual
#check StrongListColoring.nextPrime
#check StrongListColoring.strongTwoDelta
#check StrongListColoring.leastPrimeBound

open StrongListColoring
open scoped Classical

example {V B C : Type*} [Fintype V] [Fintype B] (G : SimpleGraph V) (part : V → B)
    (p : ℕ) (hp : p.Prime) (ho : 2 < p)
    (hG : ∀ u v, G.Adj u v → G.degree u + G.degree v < p)
    (hpart : ∀ b, (Finset.univ.filter fun v => part v = b).card ≤ p-1)
    (L : V → Finset C) (hL : ∀ v, p-1 ≤ (L v).card) :
    ATBound (G ⊔ partitionCliques part) (p-1) ∧
    ∃ c : V → C, (∀ v, c v ∈ L v) ∧
      ∀ u v, G.Adj u v ∨ (u ≠ v ∧ part u = part v) → c u ≠ c v := by
  obtain ⟨_,ha,hl,_⟩ := primeOre C G part hp ho hG hpart
  exact ⟨ha,hl L hL⟩
