import Tapes

#print axioms Tapes.Crossing.ternary
#print axioms Tapes.Crossing.square
#print axioms Tapes.Crossing.Cross.prod
#print axioms Tapes.Crossing.family
#print axioms Tapes.Gram.packetIdentity
#print axioms Tapes.Gram.edgeIdentity
#print axioms Tapes.Gram.budget
#print axioms Tapes.Gram.cover
#print axioms Tapes.Gram.descent
#print axioms Tapes.Gram.blocks
#print axioms Tapes.Gram.ordinaryBlocks
#print axioms Tapes.Laurent.balance
#print axioms Tapes.Laurent.throughZero
#print axioms Tapes.Laurent.expandValue
#print axioms Tapes.Laurent.atZero
#print axioms Tapes.Laurent.offZero
#print axioms Tapes.Laurent.polynomialClosure
#print axioms Tapes.Laurent.geometric
#print axioms Tapes.Laurent.sparseFull
#print axioms Tapes.Laurent.termwiseFull
#print axioms Tapes.Laurent.widthsSeven
#print axioms Tapes.Laurent.certified
#print axioms Tapes.Laurent.mmEntry
#print axioms Tapes.Laurent.throughSeven

#check Tapes.Crossing.family
#check Tapes.Gram.ordinaryBlocks
#check Tapes.Laurent.throughSeven
#check Tapes.Laurent.mmEntry

#print axioms Tapes.Triangles.strip
#print axioms Tapes.Triangles.goodOut
#print axioms Tapes.Triangles.closedLocus
#print axioms Tapes.Triangles.impossible
#print axioms Tapes.Triangles.exactTwo
#check Tapes.Triangles.exactTwo
#print axioms Tapes.Return.exchange
#print axioms Tapes.Return.rankLower
#print axioms Tapes.Return.rankUpper
#print axioms Tapes.Return.binary
#check Tapes.Return.binary

-- Public signatures prevent extra unproved conditions from entering the results.
open Tapes

example (R : Type) [CommRing R] (k s : ℕ) :
    Crossing.Cross (Fin (3^k * s^2)) R := Crossing.family R k s

example (K : Type) [Field K] [Infinite K] :
    Laurent.borderLE 22 (Laurent.mm K 7 false) :=
  Laurent.throughSeven K 7 false (by decide) (by decide)

example : IsGreatest {q | Triangles.unit q ∈ Set.range (@Triangles.out q)} 2 ∧
    IsGreatest {q | Triangles.unit q ∈ closure (Set.range (@Triangles.out q))} 2 :=
  Triangles.exactTwo

example (K : Type) [Field K] : IsLeast {r | Return.hasRankAtMost (Fin 2) K r} 4 :=
  (Return.binary K).1

-- The sparse join has a valid product count but a wrong row relabeling
-- changes the tensor. Also check that removing a product fails validation.
example : Laurent.valid (Laurent.join 3 Laurent.sparse Laurent.sparse) 7 false = false := by
  decide +kernel

example : Laurent.valid (Laurent.join 4 Laurent.sparse Laurent.sparse).tail 7 false = false := by
  decide +kernel

#print axioms Tapes.Triangles.group
#print axioms Tapes.Triangles.higherLower
#print axioms Tapes.Triangles.allOrders
#print axioms Tapes.Laurent.allJoins
#check Tapes.Triangles.allOrders

example (J : Type) [Fintype J] [Nonempty J] :
    IsGreatest {q | Triangles.higherUnit J q ∈ Set.range (@Triangles.higherOut J _ q)} 2 ∧
    IsGreatest {q | Triangles.possible J q} 2 := Triangles.allOrders J

-- Keep the product count and all labels fixed but reverse a coefficient sign.
def mutated : Laurent.Tape :=
  Laurent.sparse.modify 0 fun t =>
    (t.1.modify 0 (fun a => {a with neg := !a.neg}), t.2)

example : Laurent.cost (Laurent.join 4 mutated mutated) = (168,292) ∧
    Laurent.check (Laurent.join 4 mutated mutated) 7 false = false := by decide +kernel

#print axioms Tapes.Laurent.everyField
#check Tapes.Laurent.everyField
example (K : Type) [Field K] :
    Laurent.borderLE 22 (Laurent.mm (AlgebraicClosure K) 7 false) :=
  Laurent.everyField K 7 false (by decide) (by decide)

example {F J : Type} [Field F] [CharZero F] [Fintype J] (u : F) (hu : u^2 = -1)
    (x y : J → Gram.Rows F) :
    let a := fun j => Gram.chart u ∘ x j
    let b := fun j => Gram.chart u ∘ y j
    let dot := fun i k => ∑ j, (x j i 0*y j k 0+x j i 1*y j k 1+x j i 2*y j k 2+x j i 3*y j k 3)
    (∀ i, Gram.complete (Gram.squareBlock a b) (.inl i) / 2 = dot i i) ∧
    (∀ e, Gram.decode (Gram.generalBlock a b) (Gram.generalBlock b a) (Gram.squareBlock a b) e /
      3072 = dot (Gram.l e) (Gram.r e)) :=
  Gram.ordinaryBlocks u hu x y

#print axioms Tapes.Cycle.Path.impossible
#print axioms Tapes.Cycle.noScalar
#print axioms Tapes.Cycle.noPlain
#print axioms Tapes.Cycle.Full.plural
#print axioms Tapes.Cycle.noDistinct
#print axioms Tapes.Cycle.noPair
#print axioms Tapes.Cycle.Game.opposite
#print axioms Tapes.Cycle.Game.doubleAdjacent
#print axioms Tapes.Cycle.Game.doubleOpposite
#print axioms Tapes.Cycle.noTri
#print axioms Tapes.Cycle.atLeastFour
#print axioms Tapes.Cycle.arbitraryLower
#print axioms Tapes.Cycle.returnsFour
#print axioms Tapes.Cycle.minimum
#print axioms Tapes.Cycle.no_separated_site
#print axioms Tapes.Cycle.lastRank
#print axioms Tapes.Cycle.allMarginals
#check Tapes.Cycle.minimum
#check Tapes.Cycle.allMarginals

example (K : Type) [Field K] (A B C D : Type)
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (F : A → B → C → D → K) (hn : Cycle.Nonzero F) (hr : Cycle.Returns F) :
    ¬ Cycle.hasRank F 3 := fun h => by have := Cycle.arbitraryLower hn hr h; omega

example (K : Type) [Field K] : IsLeast {r | Cycle.possible K r} 4 := Cycle.minimum K

-- This obstruction applies without a bound on the number of simple summands.
example (K X Y Z W : Type) [Field K] [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    (F : X → Y → Z → W → K) (hn : Cycle.Nonzero F) (hr : Cycle.Returns F) :
    2 ≤ (Cycle.marginal F).rank ∧ 2 ≤ (Cycle.marginal (Cycle.rotate F)).rank ∧
    2 ≤ (Cycle.marginal (Cycle.rotate (Cycle.rotate F))).rank ∧
    2 ≤ (Cycle.marginal (Cycle.rotate (Cycle.rotate (Cycle.rotate F)))).rank :=
  Cycle.allMarginals hn hr

#print axioms Tapes.Rect.specialize
#print axioms Tapes.Rect.border_place
#print axioms Tapes.Rect.red_rank
#print axioms Tapes.Rect.fixed_point
#print axioms Tapes.Rect.Fixed.exact_reduction
#print axioms Tapes.Rect.balance
#print axioms Tapes.Rect.Normal.shared_minor
#print axioms Tapes.Rect.common
#print axioms Tapes.Rect.Common.budgets
#print axioms Tapes.Rect.exceptional
#print axioms Tapes.Rect.Rows.Squares.first_zero
#print axioms Tapes.Rect.Rows.Squares.second_zero
#print axioms Tapes.Rect.Table.independent
#print axioms Tapes.Rect.Table.span
#print axioms Tapes.Rect.Transfer.forced
#print axioms Tapes.Rect.Transfer.reduced_square
#print axioms Tapes.Rect.Limit.impossible
#print axioms Tapes.Laurent.fullLower
#print axioms Tapes.Laurent.restore
#print axioms Tapes.Laurent.lower
#print axioms Tapes.Laurent.exactInfinite
#print axioms Tapes.Laurent.exactGeometric
#print axioms Tapes.Laurent.laurentLE.baseChange
#print axioms Tapes.Laurent.series_identity
#print axioms Tapes.Laurent.tapeLaurent
#print axioms Tapes.Laurent.laurentUpper
#print axioms Tapes.Laurent.laurentLower
#print axioms Tapes.Laurent.exactLaurent
#print axioms Tapes.Laurent.exactRanks
#check Tapes.Laurent.exactRanks

example (K : Type) [Field K] (n : ℕ) (m : Bool)
    (hl : 1 ≤ n) (hu : n ≤ if m then 4 else 7) :
    IsLeast {r | Laurent.borderLE r (Laurent.mm (AlgebraicClosure K) n m)}
      (if m then 3*n-1 else 3*n+1) ∧
    IsLeast {r | Laurent.laurentLE r (Laurent.mm K n m)}
      (if m then 3*n-1 else 3*n+1) :=
  Laurent.exactRanks K n m hl hu

example (K : Type) [Field K] :
    ¬ Laurent.borderLE 18 (Laurent.mm (AlgebraicClosure K) 6 false) :=
  Laurent.fullLower _ 6 (by decide) (by decide)

example (K : Type) [Field K] :
    ¬ Laurent.laurentLE 21 (Laurent.mm K 7 false) := by
  intro h
  have he := Laurent.laurentLower K 7 false (by decide) (by decide) h
  exact (by decide : ¬ 22 ≤ 21) he

example (K : Type) [Field K] :
    ¬ Laurent.laurentLE 10 (Laurent.mm K 4 true) := by
  intro h
  have he := Laurent.laurentLower K 4 true (by decide) (by decide) h
  exact (by decide : ¬ 11 ≤ 10) he

#print axioms Tapes.Laurent.borderLE.pad
#print axioms Tapes.Laurent.tensor_entry
#print axioms Tapes.Laurent.padded
#print axioms Tapes.Laurent.tensorLaurent
#print axioms Tapes.Laurent.tensorGeometric
#print axioms Tapes.Laurent.exactTensor
#check Tapes.Laurent.exactTensor

-- Check the unpadded tensors with the deleted input absent at the type level.
example (K : Type) [Field K] (n : ℕ) (m : Bool)
    (hl : 1 ≤ n) (hu : n ≤ if m then 4 else 7) :
    IsLeast {r | Laurent.borderLE r (Laurent.tensor (AlgebraicClosure K) n m)}
      (if m then 3*n-1 else 3*n+1) ∧
    IsLeast {r | Laurent.laurentLE r (Laurent.tensor K n m)}
      (if m then 3*n-1 else 3*n+1) :=
  Laurent.exactTensor K n m hl hu

example : Fintype.card (Laurent.Input 4 true) = 7 ∧
    Fintype.card (Laurent.Input 7 false) = 14 := by decide +kernel
