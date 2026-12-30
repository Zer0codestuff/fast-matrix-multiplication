import RectangularRanks
/-! Field descent of the rectangular rank lower bounds. -/
namespace M3Foundation
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty P] [Nonempty Q] [Nonempty S]

theorem MatrixTape.BrentExact.rect323_allFields
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P = 3) (hq : Fintype.card Q = 2)
    (hs : Fintype.card S = 3) : 15 ≤ Fintype.card I := by
  exact (h.map (algebraMap K (AlgebraicClosure K))).rect323 hp hq hs

theorem MatrixTape.BrentExact.rect223_allFields
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P = 2) (hq : Fintype.card Q = 2)
    (hs : Fintype.card S = 3) : 11 ≤ Fintype.card I := by
  exact (h.map (algebraMap K (AlgebraicClosure K))).rect223 hp hq hs

#print axioms MatrixTape.BrentExact.rect323_allFields
#print axioms MatrixTape.BrentExact.rect223_allFields
end M3Foundation
