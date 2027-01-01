import VPlaneKnownCoeffs
import CNoConicProof07

/-! Native double-plane support restriction reused from the certified
no-conic proof. Add a single *actual* old station whose owned solo
coordinate vanishes on the normalized section; the augmented ternary
space is genuinely dimension three. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
variable {D:ExactTriangleChart K} {J:Finset (Fin 10)}

-- Keep the generic rank/double-plane and the chart-specific incidence
-- separate, so the former can be reused by other terminal strata.
theorem plane_adjoin_support_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) TriangleSlots} (h:T.BrentExact)
    (E:Submodule K (Mat3 K)) (h2:Module.finrank K E=2)
    (B:Mat3 K) (hB:B∉E) (hB0:B≠0)
    (L:Finset TriangleSlots) (hL:L.card≤10)
    (hs:supported T L E) (hb:∀i∉L,T.gamma B i=0)
    (p r:Vec3 K) (hp:p≠0) (hr:r≠0)
    (hc:∀C∈E,leftApply p C=0) (hw:∀C∈E,leftApply r C.transpose=0)
    (hbc:leftApply p B=0) (hbw:leftApply r B.transpose=0):False:=by
  classical
  let E':=E⊔K∙B
  have hInf:E⊓K∙B=⊥:=by
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hx.2
    have ht0:t=0:=by
      by_contra ht0
      apply hB
      have hm:=Submodule.smul_mem E t⁻¹ hx.1
      rw [←ht,smul_smul,inv_mul_cancel₀ ht0,one_smul] at hm
      exact hm
    rw [←ht,ht0,zero_smul]
    exact Submodule.zero_mem _
  have he:=Submodule.finrank_sup_add_finrank_inf_eq E (K∙B)
  rw [hInf,finrank_bot,h2,finrank_span_singleton hB0] at he
  have he3:Module.finrank K E'=3:=by change Module.finrank K ↥(E⊔K∙B)=3;omega
  have hsup:supported T L E':=by
    intro C hC i hi
    obtain ⟨Y,hY,Z,hZ,rfl⟩:=Submodule.mem_sup.mp hC
    obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hZ
    change T.gammaLin (Y+c • B) i=0
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    change T.gamma Y i+c*T.gamma B i=0
    rw [hs Y hY i hi,hb i hi,mul_zero,add_zero]
  have hc':∀C∈E',leftApply p C=0:=by
    intro C hC
    obtain ⟨Y,hY,Z,hZ,rfl⟩:=Submodule.mem_sup.mp hC
    obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hZ
    have hY' := hc Y hY
    rw [leftApply_eq_vecMul] at hY' hbc ⊢
    simp [Matrix.vecMul_add,Matrix.vecMul_smul,hY',hbc]
  have hw':∀C∈E',leftApply r C.transpose=0:=by
    intro C hC
    obtain ⟨Y,hY,Z,hZ,rfl⟩:=Submodule.mem_sup.mp hC
    obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hZ
    rw [Matrix.transpose_add,Matrix.transpose_smul]
    have hY' := hw Y hY
    rw [leftApply_eq_vecMul] at hY' hbw ⊢
    simp [Matrix.vecMul_add,Matrix.vecMul_smul,hY',hbw]
  have hh:=M3NoConic.native_double_plane_support_three_far h (by decide) L E' hsup he3 p r hp hr hc' hw'
  omega

namespace VFullactiveGroup
variable (G:VFullactiveGroup D J)

theorem old_B_not_in_range (j:Fin 2):normalB (K:=K) j∉G.physical.range:=by
  intro h
  obtain ⟨x,hx⟩:=h
  fin_cases j
  · have hm:Sum.inl (7:Fin 11)∈activeSlice (D.C.extend D.R).rotate.rotate (normalB (K:=K) 0):=by rw [D.B_support (0:Fin 2)];decide
    have hn:(D.C.extend D.R).beta (normalB (K:=K) 0) (Sum.inl 7)≠0:=by
      change (D.C.extend D.R).rotate.rotate.gamma (normalB (K:=K) 0) (Sum.inl 7)≠0
      simpa [activeSlice] using hm
    exact hn (hx ▸ G.physical_old7_zero x)
  · have hm:Sum.inl (8:Fin 11)∈activeSlice (D.C.extend D.R).rotate.rotate (normalB (K:=K) 1):=by rw [D.B_support (1:Fin 2)];decide
    have hn:(D.C.extend D.R).beta (normalB (K:=K) 1) (Sum.inl 8)≠0:=by
      change (D.C.extend D.R).rotate.rotate.gamma (normalB (K:=K) 1) (Sum.inl 8)≠0
      simpa [activeSlice] using hm
    exact hn (hx ▸ G.physical_old8_zero x)

include G in
theorem old_B_nonzero (j:Fin 2):normalB (K:=K) j≠0:=by
  intro he
  exact G.old_B_not_in_range j (he.symm ▸ Submodule.zero_mem _)

theorem physical_range_dim_two (hJ:J.card=3):Module.finrank K G.physical.range=2:=by
  have hn:J.Nonempty:=Finset.card_pos.mp (by omega)
  have he:=G.E_dim hn
  rw [LinearMap.finrank_range_of_inj G.physical_inj]
  omega

end VFullactiveGroup
#print axioms plane_adjoin_support_impossible
#print axioms VFullactiveGroup.old_B_not_in_range
end M3TwoTriangle
