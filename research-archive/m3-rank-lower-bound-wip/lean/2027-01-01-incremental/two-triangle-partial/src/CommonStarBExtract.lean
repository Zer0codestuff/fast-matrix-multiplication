import CommonStarBFullSandwich

/-! A nonzero normalized annihilator test has nonzero B20 and
B21. Subtract the old B tests to obtain the rank-one native
B*=e2⊗r, with r0=1, r1≠0 and fSix=-r/r1.
If x1≠0 the same exact column sandwich forces r=h. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

structure StarBData where
  r:Vec3 K
  r0:r 0=1
  r1:r 1≠0
  f5:D.fFive=r
  f6:D.fSix=-(r 1)⁻¹ • r
  mem:dyad (![0,0,1]:Vec3 K) r∈D.StarAnn
  nonzeroShear : (D.C.x 1 ≠ 0) → (r = (![1,1,0]:Vec3 K))

noncomputable def starBData (h2:Module.finrank K D.codeVf=2) (l:Vec2 K)
    (hc:l 0≠0) (hd:l 1≠0) (h3:(D.starOut l).card=3) (heq:D.starOut l=D.fwdZeroU):StarBData D:=by
  let ex:=D.starAnn_nonzero_old_zero h2 (heq ▸ h3)
  let B:=Classical.choose ex
  have hB:= (Classical.choose_spec ex).1
  have hB0:= (Classical.choose_spec ex).2.1
  have h7:= (Classical.choose_spec ex).2.2.1
  have h8:= (Classical.choose_spec ex).2.2.2.1
  have h10:= (Classical.choose_spec ex).2.2.2.2
  have hN1:(normalB 1:Mat3 K)=dyad (![1,0,0]:Vec3 K) ![1,1,0]:=by
    ext p q;fin_cases p <;>fin_cases q <;>simp [normalB,triColStd,triRowStd,basisE,flip2,dyad,Matrix.vecMulVec_apply]
  have hN0:(normalB 0:Mat3 K)=dyad (![0,1,0]:Vec3 K) ![0,1,0]:=by
    ext p q;fin_cases p <;>fin_cases q <;>simp [normalB,triColStd,triRowStd,basisE,flip2,dyad,Matrix.vecMulVec_apply]
  have he:=D.star_B_col0 l hc hd h3 heq B hB h7 h8 h10
  have hh:=D.star_B_col1 l hc hd h3 heq B hB h7 h8 h10
  have hB10:=D.Vactive_ann_B10_zero B hB
  have hb0:D.betaKnown B 0=B 0 0:=by rw [D.betaKnown0,hB10,add_zero]
  have hb5:D.betaKnown B 5=B 2 0:=by rw [D.betaKnown5,hB10,mul_zero,sub_zero]
  have hb6:D.betaKnown B 6=B 2 1:=D.betaKnown6 B
  have hB01:B 0 1=B 0 0:=by
    have hh:=congrFun (congrFun he (0:Fin 3)) (1:Fin 3)
    change B 0 1=D.betaKnown B 0*(1*1)+D.betaKnown B 4*(0*1)+D.betaKnown B 5*(0*D.fFive 1) at hh
    simpa [hb0] using hh
  have hp0:B 2 0=B 2 0*D.fFive 0:=by
    have hh:=congrFun (congrFun he (2:Fin 3)) (0:Fin 3)
    change B 2 0=D.betaKnown B 0*(0*1)+D.betaKnown B 4*(0*0)+D.betaKnown B 5*(1*D.fFive 0) at hh
    simpa [hb5] using hh
  have hp1:B 2 1=B 2 0*D.fFive 1:=by
    have hh:=congrFun (congrFun he (2:Fin 3)) (1:Fin 3)
    change B 2 1=D.betaKnown B 0*(0*1)+D.betaKnown B 4*(0*1)+D.betaKnown B 5*(1*D.fFive 1) at hh
    simpa [hb5] using hh
  have h20:B 2 0≠0:=by
    intro hz
    rw [hb5,hz,zero_smul,add_zero] at he
    have hker:D.R.betaLin B=0:=by
      have hB':B=D.betaKnown B 0 • normalB 1+D.betaKnown B 4 • normalB 0:=by rwa [hN1,hN0]
      rw [hB',map_add,map_smul,map_smul,
        beta_residual_zero (D.C.extend D.R) D.R (fun B i=>rfl) _ _ (D.B_support 1),
        beta_residual_zero (D.C.extend D.R) D.R (fun B i=>rfl) _ _ (D.B_support 0),smul_zero,smul_zero,zero_add]
    exact hB0 (D.normalV.normalized_zero B (D.starAnn_normal_of_old_zero B h7 h8) hker)
  have r0:D.fFive 0=1:=by
    apply mul_left_cancel₀ h20
    simpa using hp0.symm
  have h21:B 2 1≠0:=by
    intro hz
    have h:=congrFun hh.2 (0:Fin 3)
    simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hb5,hb6,hz,r0,h20] at h
  have r1:D.fFive 1≠0:=by intro hz;apply h21;rw [hp1,hz,mul_zero]
  have hrel:D.fSix=-(D.fFive 1)⁻¹ • D.fFive:=by
    funext j
    have h:=congrFun hh.2 j
    change D.betaKnown B 5*D.fFive j+D.betaKnown B 6*D.fSix j=0 at h
    rw [hb5,hb6,hp1] at h
    change D.fSix j=-(D.fFive 1)⁻¹*D.fFive j
    apply mul_left_cancel₀ r1
    field_simp [r1]
    have h':D.fFive j+D.fFive 1*D.fSix j=0:=by
      apply mul_left_cancel₀ h20
      linear_combination h
    linear_combination h'
  have hmem:dyad (![0,0,1]:Vec3 K) D.fFive∈D.StarAnn:=by
    have hs:=Submodule.sub_mem D.StarAnn (Submodule.sub_mem D.StarAnn hB
      (Submodule.smul_mem D.StarAnn (D.betaKnown B 0) (D.normalB_mem_starAnn 1)))
      (Submodule.smul_mem D.StarAnn (D.betaKnown B 4) (D.normalB_mem_starAnn 0))
    have hz:D.betaKnown B 5 • dyad (![0,0,1]:Vec3 K) D.fFive=
        B-D.betaKnown B 0 • normalB 1-D.betaKnown B 4 • normalB 0:=by
      have he':B=D.betaKnown B 0 • normalB 1+D.betaKnown B 4 • normalB 0+
          D.betaKnown B 5 • dyad (![0,0,1]:Vec3 K) D.fFive:=by rwa [hN1,hN0]
      calc
        _=(D.betaKnown B 0 • normalB 1+D.betaKnown B 4 • normalB 0+
            D.betaKnown B 5 • dyad (![0,0,1]:Vec3 K) D.fFive)-
            D.betaKnown B 0 • normalB 1-D.betaKnown B 4 • normalB 0:=by abel
        _=_:=congrArg (fun M=>M-D.betaKnown B 0 • normalB 1-D.betaKnown B 4 • normalB 0) he'.symm

    rw [←hz,hb5] at hs
    have hs':=Submodule.smul_mem D.StarAnn (B 2 0)⁻¹ hs
    rwa [smul_smul,inv_mul_cancel₀ h20,one_smul] at hs'
  refine ⟨D.fFive,r0,r1,rfl,hrel,hmem,?_⟩
  intro hx1
  have h6:D.fSix= -(![1,1,0]:Vec3 K):=by
    have hβ3:D.betaKnown B 3=B 0 0+D.C.x 1*B 2 1:=by rw [D.betaKnown3,hB01]
    funext j
    have h:=congrFun hh.1 j
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,hb0,hβ3,hb6] at h
    change D.fSix j= -(![1,1,0]:Vec3 K) j
    apply mul_left_cancel₀ (mul_ne_zero hx1 h21)
    linear_combination -h
  have he':D.fFive=D.fFive 1 • (![1,1,0]:Vec3 K):=by
    funext j
    have hh':=congrFun hrel j
    rw [h6] at hh'
    change -(![1,1,0]:Vec3 K) j=-(D.fFive 1)⁻¹*D.fFive j at hh'
    change D.fFive j=D.fFive 1*(![1,1,0]:Vec3 K) j
    field_simp [r1] at hh'
    linear_combination hh'
  have h1:D.fFive 1=1:=by
    have hz:=congrFun he' (0:Fin 3)
    simpa [Pi.smul_apply,smul_eq_mul,r0] using hz.symm
  rwa [h1,one_smul] at he'

end ExactTriangleChart
#print axioms ExactTriangleChart.starBData
end M3TwoTriangle
