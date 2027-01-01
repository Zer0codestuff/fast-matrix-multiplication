import SupportedRelationRank
import CriticalMaskSets
import NormalizedCorners
import RestrictedTape

/-! Common-STAR preliminary native annihilator. The rank-two product
code is supported on the literal nonzero top-mask labels, hence
subtracts two dimensions from their held V-bank span. Every test in
its trace annihilator has B10=0 from the native zero sandwich; this
adds the literal known V2 to that span. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "TFwd" => M3Foundation.TwoTriangle.forward

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

noncomputable def fwdActiveU:Finset (Fin 10):=Finset.univ\D.fwdZeroU

noncomputable def VactiveSpan:Submodule K (Mat3 K):=labelSpan (K:=K) D.R.V D.fwdActiveU

theorem fwdCode_supported:D.codeVf≤coordinateSupport D.fwdActiveU:=by
  classical
  apply Submodule.span_le.mpr
  rintro w ⟨ij,rfl⟩
  apply (coordinateSupport_iff _ _).mpr
  intro i hi
  have hz:i∈D.fwdZeroU:=by simpa [fwdActiveU] using hi
  have he:maskEval (TFwd (D.C.x 5)) (D.R.U i)=0:=(Finset.mem_filter.mp hz).2
  have h0:=congrFun he ij.1
  change M3Foundation.TwoTriangle.ev (TFwd (D.C.x 5) ij.1) (D.R.U i)=0 at h0
  simp [productWord,wordsOf,h0]

theorem VactiveSpan_rank (h2:Module.finrank K D.codeVf=2):Module.finrank K D.VactiveSpan+2≤D.fwdActiveU.card:=by
  have he:=support_relation_rank_budget D.R.V D.fwdActiveU D.codeVf D.codeVf_le D.fwdCode_supported
  rw [h2] at he
  exact he

theorem Vactive_ann_beta_zero (B:Mat3 K) (hB:B∈normalTests D.VactiveSpan) (i:Fin 10) (hi:i∈D.fwdActiveU):D.R.beta B i=0:=by
  exact D.R.beta_zero_of_normal _ B hB i (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)

theorem beta_B10_eq (B:Mat3 K):M3Foundation.TwoTriangle.beta B (D.C.V 2)=B 1 0:=by
  simp [M3Foundation.TwoTriangle.beta,M3Foundation.TwoTriangle.ev,Fintype.sum_prod_type,Fin.sum_univ_succ,
    M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
    Matrix.transpose_apply,dyad,Matrix.vecMulVec_apply]

-- Shear-independent U10/W10 native contraction. Derive the residual
-- sum zero from the full Brent evaluation and the exact known chart.
theorem Vactive_ann_B10_zero (B:Mat3 K) (hB:B∈normalTests D.VactiveSpan):B 1 0=0:=by
  classical
  have h:=M3Foundation.TwoTriangle.residual_eval D.C D.R D.exact
    (M3Foundation.TwoTriangle.coord 1 0) B.transpose (M3Foundation.TwoTriangle.coord 1 0)
  have he (i:Fin 10):M3Foundation.TwoTriangle.ev (M3Foundation.TwoTriangle.coord 1 0) (D.R.U i)*
      M3Foundation.TwoTriangle.ev B.transpose (D.R.V i)*M3Foundation.TwoTriangle.ev (M3Foundation.TwoTriangle.coord 1 0) (D.R.W i)=0:=by
    by_cases hi:i∈D.fwdActiveU
    · have hβ:=D.Vactive_ann_beta_zero B hB i hi
      have hh:M3Foundation.TwoTriangle.ev B.transpose (D.R.V i)=0:=by
        rwa [←raw_beta_eq D.R B i] at hβ
      rw [hh,mul_zero,zero_mul]
    · have hz:i∈D.fwdZeroU:=by simpa [fwdActiveU] using hi
      have hh:=congrFun ((Finset.mem_filter.mp hz).2) (0:Fin 2)
      have hz':M3Foundation.TwoTriangle.ev (M3Foundation.TwoTriangle.coord 1 0) (D.R.U i)=0:=by
        simpa [maskEval,M3Foundation.TwoTriangle.forward] using hh
      rw [hz',zero_mul,zero_mul]
  simp_rw [he] at h
  simp only [Finset.sum_const_zero] at h
  have hNative:M3Foundation.TwoTriangle.native (M3Foundation.TwoTriangle.coord 1 0) B.transpose
      (M3Foundation.TwoTriangle.coord 1 0)=0:=by
    simp [M3Foundation.TwoTriangle.native,M3Foundation.TwoTriangle.coord,Fin.sum_univ_succ]
  rw [hNative,zero_sub] at h
  have hsum:(∑ i:Fin 11,M3Foundation.TwoTriangle.ev (M3Foundation.TwoTriangle.coord 1 0) (D.C.U i)*
      M3Foundation.TwoTriangle.ev B.transpose (D.C.V i)*M3Foundation.TwoTriangle.ev (M3Foundation.TwoTriangle.coord 1 0) (D.C.W i))=B 1 0:=by
    rw [Finset.sum_eq_single (2:Fin 11)]
    · simp only [M3Foundation.TwoTriangle.ev_coord]
      simp [M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.Chart.V,
        M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
        M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply,
        M3Foundation.TwoTriangle.ev,Fintype.sum_prod_type,Fin.sum_univ_succ,Matrix.transpose_apply]
    · intro i hi hne
      fin_cases i <;>try exact False.elim (hne rfl)
      all_goals simp [M3Foundation.TwoTriangle.ev_coord,M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.Chart.W,
        M3Foundation.TwoTriangle.dyad,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,
        M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply]
    · simp

  rw [hsum] at h
  exact neg_eq_zero.mp h.symm

theorem Vactive_contains_V2:D.C.V 2∈D.VactiveSpan:=by
  by_contra hn
  obtain ⟨f,hf,hker⟩:=Submodule.exists_le_ker_of_notMem hn
  obtain ⟨B,hB⟩:=traceLinearMap_surjective f
  have hnorm:B∈normalTests D.VactiveSpan:=by
    apply (mem_normalTests _ _).mpr
    intro V hV
    rw [hB]
    exact LinearMap.mem_ker.mp (hker hV)
  have h0:=D.Vactive_ann_B10_zero B hnorm
  have he:traceLinearMap B (D.C.V 2)=0:=by
    change (D.C.extend D.R).beta B (Sum.inl 2)=0
    rw [←raw_beta_eq (D.C.extend D.R) B (Sum.inl 2)]
    exact (D.beta_B10_eq B).trans h0

  exact hf (hB ▸ he)

end ExactTriangleChart
#print axioms ExactTriangleChart.VactiveSpan_rank
#print axioms ExactTriangleChart.Vactive_ann_B10_zero
#print axioms ExactTriangleChart.Vactive_contains_V2
end M3TwoTriangle
