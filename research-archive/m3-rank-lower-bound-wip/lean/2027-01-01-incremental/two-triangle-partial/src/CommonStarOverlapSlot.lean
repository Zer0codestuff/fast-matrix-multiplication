import CommonStarOverlapOne

/-! The unique old overlap factor belongs to the same literal
five-dimensional zero-top bank as the four pure factors. Among
the old C union, only its two solo U factors 9/10 can do so. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

theorem ESeven_entry_constraints (M:Mat3 K) (hM:M∈ESeven):M 0 0=-M 1 0∧M 1 1=0:=by
  classical
  obtain ⟨z,rfl⟩:=hM
  exact ⟨rfl,rfl⟩

theorem thirdPure_zero_span (l:Vec2 K) (hsub:D.starOut l⊆D.fwdZeroU):
    labelSpan (K:=K) (D.C.extend D.R).U (D.thirdPure l)≤
      ESeven⊓(maskEval (M3Foundation.TwoTriangle.forward (D.C.x 5))).ker:=by
  classical
  apply Submodule.span_le.mpr
  rintro M ⟨⟨i,hi⟩,rfl⟩
  rcases i with i|i
  · have h8:i=8:=by simpa using (oldKnownSet_inl_iff _ _ _).mp hi
    subst i
    constructor
    · apply embedSeven_constraints
      all_goals simp [M3Foundation.TwoTriangle.Chart.extend,M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,
        dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh]
    · apply LinearMap.mem_ker.mpr
      funext j
      fin_cases j <;>simp [M3Foundation.TwoTriangle.Chart.extend,M3Foundation.TwoTriangle.Chart.U,
        M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply,
        maskEval,M3Foundation.TwoTriangle.forward,M3Foundation.TwoTriangle.ev_add,M3Foundation.TwoTriangle.ev_smul,
        M3Foundation.TwoTriangle.ev_coord]
  · have hz:i∈D.fwdZeroU:=hsub ((oldKnownSet_inr_iff _ _ _).mp hi)
    exact ⟨embedSeven_constraints _ (D.residual_U_constraints i).1 (D.residual_U_constraints i).2,
      LinearMap.mem_ker.mpr (Finset.mem_filter.mp hz).2⟩

theorem thirdMixed_slot (l:Vec2 K) (hc:l 0≠0) (hd:l 1≠0) (h3:(D.starOut l).card=3)
    (hsub:D.starOut l⊆D.fwdZeroU):
    D.thirdMixed l={Sum.inl (9:Fin 11)}∨D.thirdMixed l={Sum.inl (10:Fin 11)}:=by
  classical
  obtain ⟨hone,heq⟩:=D.thirdOverlap_one l hc hd h3
  obtain ⟨i,hi⟩:=Finset.card_eq_one.mp hone
  have hm:i∈D.thirdMixed l:=by rw [hi];simp
  have hold:=D.thirdMixed_subset_old l hm
  have hU:((D.C.extend D.R).U i)∈labelSpan (K:=K) (D.C.extend D.R).U (D.thirdPure l):=by
    rw [←heq]
    exact (le_sup_right : labelSpan (K:=K) (D.C.extend D.R).U (D.thirdMixed l)≤_ ) (Submodule.subset_span ⟨⟨i,hm⟩,rfl⟩)
  have he:=D.thirdPure_zero_span l hsub hU
  have hs:=ESeven_entry_constraints _ he.1
  have htop:=LinearMap.mem_ker.mp he.2
  rw [oldCset_eq] at hold
  rcases i with i|i
  · have hmem:i∈({0,1,2,4,9,10}:Finset (Fin 11)):=(oldKnownSet_inl_iff _ _ _).mp hold
    change D.C.U i 0 0=-D.C.U i 1 0∧D.C.U i 1 1=0 at hs
    have h0:=congrFun htop (0:Fin 2)
    have h1:=congrFun htop (1:Fin 2)
    change M3Foundation.TwoTriangle.ev (M3Foundation.TwoTriangle.forward (D.C.x 5) 0) (D.C.U i)=0 at h0
    change M3Foundation.TwoTriangle.ev (M3Foundation.TwoTriangle.forward (D.C.x 5) 1) (D.C.U i)=0 at h1
    fin_cases i
    all_goals first
      | exact False.elim (by simpa using hmem)
      | exact Or.inl hi
      | exact Or.inr hi
      | simp [M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,
          M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,
          M3Foundation.TwoTriangle.forward,M3Foundation.TwoTriangle.ev_add,M3Foundation.TwoTriangle.ev_smul,
          M3Foundation.TwoTriangle.ev_coord] at hs h0 h1
  · exact False.elim (Finset.notMem_empty i ((oldKnownSet_inr_iff _ _ _).mp hold))

end ExactTriangleChart
#print axioms ExactTriangleChart.thirdPure_zero_span
#print axioms ExactTriangleChart.thirdMixed_slot
end M3TwoTriangle
