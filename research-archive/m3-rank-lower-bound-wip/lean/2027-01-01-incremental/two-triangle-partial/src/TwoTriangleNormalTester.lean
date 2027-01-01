import NormalizedTester

/-! The two old station tests form exactly the coefficient kernel in
each target. Their own solo evaluations normalize the physical test
section. All three native normalizers are constructed from the full
exact chart and its actual station support equalities. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
local notation "STape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) TriangleSlots
local notation "RTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 10)

def betaAt (T:STape) (i:TriangleSlots):Mat3 K→ₗ[K]K where
  toFun B:=T.beta B i
  map_add' B C:=congrFun (T.betaLin.map_add B C) i
  map_smul' t B:=congrFun (T.betaLin.map_smul t B) i

theorem beta_at_nonzero_of_mem (T:STape) (B:Mat3 K) (g:Fin 3→Fin 11)
    (hB:activeSlice T.rotate.rotate B=stationSet g) (i:Fin 11)
    (hi:Sum.inl i∈stationSet g):betaAt T (Sum.inl i) B≠0:=by
  classical
  rw [←hB] at hi
  change T.beta B (Sum.inl i)≠0
  exact (Finset.mem_filter.mp hi).2

theorem beta_at_zero_of_notmem (T:STape) (B:Mat3 K) (g:Fin 3→Fin 11)
    (hB:activeSlice T.rotate.rotate B=stationSet g) (i:Fin 11)
    (hi:Sum.inl i∉stationSet g):betaAt T (Sum.inl i) B=0:=by
  classical
  by_contra hn
  have hm:Sum.inl i∈activeSlice T.rotate.rotate B:=by
    simp [activeSlice,betaAt] at hn ⊢
    exact hn
  rw [hB] at hm
  exact hi hm

theorem beta_residual_zero (T:STape) (R:RTape)
    (hres:∀B i,T.beta B (Sum.inr i)=R.beta B i)
    (B:Mat3 K) (g:Fin 3→Fin 11) (hB:activeSlice T.rotate.rotate B=stationSet g):
    R.betaLin B=0:=by
  funext i
  change R.beta B i=0
  rw [←hres B i]
  exact not_station_slice_coeff_zero T.rotate.rotate B g hB i

noncomputable def old_test_normalizer (T:STape) (R:RTape)
    (hres:∀B i,T.beta B (Sum.inr i)=R.beta B i) (hR:bankSpan R.V=ESeven)
    (B₀ B₁:Mat3 K) (g₀ g₁:Fin 3→Fin 11)
    (hB₀:activeSlice T.rotate.rotate B₀=stationSet g₀)
    (hB₁:activeSlice T.rotate.rotate B₁=stationSet g₁)
    (i j:Fin 11) (hi₀:Sum.inl i∈stationSet g₀) (hj₀:Sum.inl j∉stationSet g₀)
    (hi₁:Sum.inl i∉stationSet g₁) (hj₁:Sum.inl j∈stationSet g₁):
    TestNormalizer R.betaLin:=by
  let s₀:=betaAt T (Sum.inl i)
  let s₁:=betaAt T (Sum.inl j)
  have h00:s₀ B₀≠0:=beta_at_nonzero_of_mem T B₀ g₀ hB₀ i hi₀
  have h10:s₁ B₀=0:=beta_at_zero_of_notmem T B₀ g₀ hB₀ j hj₀
  have h01:s₀ B₁=0:=beta_at_zero_of_notmem T B₁ g₁ hB₁ i hi₁
  have h11:s₁ B₁≠0:=beta_at_nonzero_of_mem T B₁ g₁ hB₁ j hj₁
  let a:=(s₀ B₀)⁻¹ • B₀
  let c:=(s₁ B₁)⁻¹ • B₁
  refine ⟨s₀,s₁,a,c,?_,?_,?_,?_,?_,?_,betaLin_ker_two R hR⟩
  · simp [a,map_smul,beta_residual_zero T R hres B₀ g₀ hB₀]
  · simp [c,map_smul,beta_residual_zero T R hres B₁ g₁ hB₁]
  · simp [a,map_smul,smul_eq_mul,h00]
  · simp [c,map_smul,h01]
  · simp [a,map_smul,h10]
  · simp [c,map_smul,smul_eq_mul,h11]

namespace ExactTriangleChart
variable {K:Type*} [Field K] (D:ExactTriangleChart K)

noncomputable def normalV:TestNormalizer D.R.betaLin:=
  old_test_normalizer (D.C.extend D.R) D.R (fun B i=>rfl) D.residual_V_span
    (normalB 0) (normalB 1) (Bidx 0) (Bidx 1) (D.B_support 0) (D.B_support 1)
    7 8 (by decide) (by decide) (by decide) (by decide)

noncomputable def normalU:TestNormalizer D.R.rotate.rotate.betaLin:=
  old_test_normalizer (D.C.extend D.R).rotate.rotate D.R.rotate.rotate (fun B i=>rfl) D.residual_U_span
    (normalA 0) (normalA 1) (Aidx 0) (Aidx 1) (D.A_support 0) (D.A_support 1)
    5 6 (by decide) (by decide) (by decide) (by decide)

noncomputable def normalW:TestNormalizer D.R.rotate.betaLin:=
  old_test_normalizer (D.C.extend D.R).rotate D.R.rotate (fun B i=>rfl) D.residual_W_span
    (normalC 0) (normalC 1) (Cidx 0) (Cidx 1) (D.C_support 0) (D.C_support 1)
    9 10 (by decide) (by decide) (by decide) (by decide)

end ExactTriangleChart
#print axioms old_test_normalizer
#print axioms ExactTriangleChart.normalV
#print axioms ExactTriangleChart.normalU
#print axioms ExactTriangleChart.normalW
end M3TwoTriangle
