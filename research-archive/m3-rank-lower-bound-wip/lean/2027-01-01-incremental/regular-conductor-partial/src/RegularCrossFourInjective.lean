import RegularCrossProjection
import RegularDyadPairProbes
/-! Four dyads are independent when two right factors share a nonzero
line with independent left factors, and the other two right factors
are outside that line with independent left factors.  The proof is
literal two-probe elimination. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native
variable {K:Type*} [Field K]

theorem dyad_four_negative_pair_injective
    (l b:Fin 4→Fin 3→K)
    (hl0:l 0≠0) (hl2:l 2∉K∙l 0) (hl1:l 1≠0) (hl3:l 3∉K∙l 1)
    (hb0:b 0≠0) (hb2:b 2= -(b 0)) (hb1:b 1∉K∙b 0) (hb3:b 3∉K∙b 0)
    (x:Fin 4→K) (h:∑ i,x i•Matrix.vecMulVec (l i) (b i)=0) : x=0:=by
  obtain ⟨p,q,hp1,hp3,hq1,hq3⟩:=dual_probes_of_nonprop (l 1) (l 3) hl1 hl3
  obtain ⟨u,v,hu0,hu2,hv0,hv2⟩:=dual_probes_of_nonprop (l 0) (l 2) hl0 hl2
  have hrel (r:Fin 3→K) :
      (x 0*dotProduct r (l 0))•b 0+(x 1*dotProduct r (l 1))•b 1+
        (x 2*dotProduct r (l 2))•b 2+(x 3*dotProduct r (l 3))•b 3=0:=by
    have hh:=congrArg (Matrix.vecMul r) h
    rw [Matrix.vecMul_sum,Matrix.vecMul_zero] at hh
    simp only [Matrix.vecMul_smul,Matrix.vecMul_vecMulVec,smul_smul,Fin.sum_univ_four] at hh
    simpa [add_assoc] using hh
  have h1:x 1=0:=by
    have hh:=hrel p
    rw [hp1,hp3,mul_one,mul_zero,zero_smul,add_zero,hb2,smul_neg] at hh
    by_contra hn
    have hrel' : x 1•b 1=((x 2*dotProduct p (l 2))-(x 0*dotProduct p (l 0)))•b 0:=by
      rw [sub_smul]
      apply sub_eq_zero.mp
      calc
        _ = (x 0*dotProduct p (l 0))•b 0+x 1•b 1+ -((x 2*dotProduct p (l 2))•b 0) := by abel
        _ = 0 := hh
    apply hb1
    exact Submodule.mem_span_singleton.mpr ⟨(x 1)⁻¹*((x 2*dotProduct p (l 2))-(x 0*dotProduct p (l 0))),by
      rw [mul_smul,←hrel',smul_smul,inv_mul_cancel₀ hn,one_smul]⟩
  have h3:x 3=0:=by
    have hh:=hrel q
    rw [hq1,hq3,mul_zero,zero_smul,add_zero,mul_one,hb2,smul_neg] at hh
    by_contra hn
    have hrel' : x 3•b 3=((x 2*dotProduct q (l 2))-(x 0*dotProduct q (l 0)))•b 0:=by
      rw [sub_smul]
      apply sub_eq_zero.mp
      calc
        _ = (x 0*dotProduct q (l 0))•b 0+ -((x 2*dotProduct q (l 2))•b 0)+x 3•b 3 := by abel
        _ = 0 := hh
    apply hb3
    exact Submodule.mem_span_singleton.mpr ⟨(x 3)⁻¹*((x 2*dotProduct q (l 2))-(x 0*dotProduct q (l 0))),by
      rw [mul_smul,←hrel',smul_smul,inv_mul_cancel₀ hn,one_smul]⟩
  have h0:x 0=0:=by
    have hh:=hrel u
    simpa [hu0,hu2,h1,h3,hb0] using hh
  have h2:x 2=0:=by
    have hh:=hrel v
    simpa [hv0,hv2,h1,h3,hb2,hb0] using hh
  funext i
  fin_cases i <;> assumption

theorem cross_four_special_injective
    (l v:Fin 4→Fin 3→K)
    (hl0:l 0≠0) (hl2:l 2∉K∙l 0) (hl1:l 1≠0) (hl3:l 3∉K∙l 1)
    (hv0:v 0≠0) (hv2:v 2∉K∙v 0)
    (hv1:v 1∉(K∙v 0)⊔(K∙v 2)) (hv3:v 3∉(K∙v 0)⊔(K∙v 2)) :
    Function.Injective (fourColumnMap (fun i=>crossDyadMap (l i) (v i)) (v 0+v 2)):=by
  let eta:=v 0+v 2
  let b:Fin 4→Fin 3→K:=fun i=>eta ⨯₃ v i
  have hb0:b 0≠0:=by
    change (v 0+v 2) ⨯₃ v 0≠0
    rw [(cross_sum_special (v 0) (v 2)).1,neg_ne_zero]
    apply crossProduct_ne_zero_iff_linearIndependent.mpr
    rw [LinearIndependent.pair_iff' hv0]
    intro t ht
    exact hv2 (Submodule.mem_span_singleton.mpr ⟨t,ht⟩)
  have hb2:b 2= -(b 0):=by
    change (v 0+v 2) ⨯₃ v 2= -((v 0+v 2) ⨯₃ v 0)
    rw [(cross_sum_special (v 0) (v 2)).1,(cross_sum_special (v 0) (v 2)).2,neg_neg]
  have hb1:b 1∉K∙b 0:=cross_proj_outside_plane (v 0) (v 2) (v 1) hv0 hv2 hv1
  have hb3:b 3∉K∙b 0:=cross_proj_outside_plane (v 0) (v 2) (v 3) hv0 hv2 hv3
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  change (∑ i,x i•Matrix.vecMulVec (l i) (b i))=0 at hx
  exact dyad_four_negative_pair_injective l b hl0 hl2 hl1 hl3 hb0 hb2 hb1 hb3 x hx

#print axioms cross_four_special_injective
end M3Atoms
