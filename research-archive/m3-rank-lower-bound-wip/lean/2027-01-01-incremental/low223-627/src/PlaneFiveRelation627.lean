import PlaneChart627
import PlaneFiveOldRelations730
/-! An actual old station isolates each of the two covered coordinates
in an exact-five exterior relation. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K]

theorem PlaneIncidence627.old_shared_zero {S:Tape730 (K:=K)} (P:PlaneIncidence627 S)
    (hplane:P.I=P.I5)
    (v:{i // i∈Finset.univ\P.I}→K) (hv:v∈exteriorRelations S (Finset.univ\P.I))
    (j:{i // i∈Finset.univ\P.I}) (hj:j.val∈P.L) (hne:j.val≠P.X):v j=0:=by
  classical
  have hc:j.val=P.j0∨j.val=P.j1:=by rw [P.hLparts] at hj;simp at hj;tauto
  rcases hc with h0|h1
  · apply relation_zero_single_support730 S (Finset.univ\P.I) j (Matrix.vecMulVec P.a0 P.r0) _ _ v hv
    · have he:j.val∈activeSlice S.rotate (Matrix.vecMulVec P.a0 P.r0):=by rw [P.hC0,h0];exact P.hj0
      simpa [activeSlice,MatrixTape.alpha] using he
    · intro i hi
      by_contra hn
      have hh:i.val∈P.C0:=by rw [←P.hC0];simpa [activeSlice,MatrixTape.alpha] using hn
      have hnI:i.val∉P.I5:=by rw [←hplane];exact (Finset.mem_sdiff.mp i.property).2
      exact hi (Subtype.ext ((P.hC0single _ hnI hh).trans h0.symm))
  · apply relation_zero_single_support730 S (Finset.univ\P.I) j (Matrix.vecMulVec P.a1 P.r1) _ _ v hv
    · have he:j.val∈activeSlice S.rotate (Matrix.vecMulVec P.a1 P.r1):=by rw [P.hC1,h1];exact P.hj1
      simpa [activeSlice,MatrixTape.alpha] using he
    · intro i hi
      by_contra hn
      have hh:i.val∈P.C1:=by rw [←P.hC1];simpa [activeSlice,MatrixTape.alpha] using hn
      have hnI:i.val∉P.I5:=by rw [←hplane];exact (Finset.mem_sdiff.mp i.property).2
      exact hi (Subtype.ext ((P.hC1single _ hnI hh).trans h1.symm))

theorem PlaneIncidence627.selector_not_atom {S:Tape730 (K:=K)} (P:PlaneIncidence627 S)
    (q p:Vec3 K) (hq:q≠0) (hp:p≠0) (hα:S.alpha (Matrix.vecMulVec q p) P.X=1):
    (activeSlice S.rotate (Matrix.vecMulVec q p)).card≠3:=by
  intro hcard
  let G:=activeSlice S.rotate (Matrix.vecMulVec q p)
  have hc:CAtom S.rotate G:=⟨hcard,q,p,hq,hp,rfl⟩
  have hX:P.X∈G:=by
    change P.X ∈ activeSlice S.rotate (Matrix.vecMulVec q p)
    simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
    change S.alpha (Matrix.vecMulVec q p) P.X ≠ 0
    rw [hα]; exact one_ne_zero
  apply P.hXold
  rcases P.allA G hc with he|he|he
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (he▸hX))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (he▸hX))
  · exact Finset.mem_union_right _ (he▸hX)

#print axioms PlaneIncidence627.old_shared_zero
#print axioms PlaneIncidence627.selector_not_atom
end M3Low627
