import CWeighted233Proof07

/-! Canonical source body: Weighted233CurveSetup -/

/-! The two nonneutral one-exception branches. These exact data
records are derived from actual stars, not assumed in the terminal. -/
namespace M3Weighted233
open M3Foundation
variable {K:Type*} [Field K] [IsAlgClosed K]

structure FirstCurveReady (C:Chart K) : Prop where
  e0:C.P.e=0
  b1:C.Kmat 2 2=1
  dNZ:C.P.d≠0
  αNZ:C.Kmat 1 1≠0
  kNZ:C.Kmat 2 1≠0
  lNZ:C.Kmat 1 2≠0
  cNZ:C.Kmat 1 0≠0
  α1NZ:1+C.Kmat 1 1≠0

structure SecondCurveReady (C:Chart K) : Prop where
  d0:C.P.d=0
  a1:C.Kmat 1 1= -1
  eNZ:C.P.e≠0
  βNZ:C.Kmat 2 2≠0
  kNZ:C.Kmat 1 2≠0
  lNZ:C.Kmat 2 1≠0
  cNZ:C.Kmat 2 0≠0
  β1NZ:1-C.Kmat 2 2≠0

theorem first_curve_ready (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k l:Fin 9)
    (hd:C.dense j) (hm:C.matching k 0) (he:C.uException l 1):FirstCurveReady C:=by
  obtain ⟨he0,hexin,hexc⟩:=Uexception1_scalar C hT ha ha1 l he
  have hf2:C.P.f (C.uvec k) 2≠0:=by simp [Params.f,hm.1.1,he0,ha,hm.1.2 2 (by decide)]
  have h20:C.Kmat 2 0=0:=by
    by_contra hn
    exact hf2 (missing_primary_incoming C hT ha ha1 k 2 0 (by decide) hm.2.1 (hm.2.2 2 (by decide)) hn)
  have hh:=C.primary_incoming_two hT ha ha1 j (hd.2 2)
  rw [h20,he0,zero_mul,zero_div,sub_zero,mul_zero] at hh
  have hb:C.Kmat 2 2=1:=by
    have hz:1-C.Kmat 2 2=0:=(mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (hd.2 0))).resolve_right (dense_primary_units C hT ha ha1 j hd).2
    linear_combination -hz
  have hk:C.Kmat 2 1≠0:=by
    intro hz
    have hh:=C.n_primary_cross_two hT ha ha1 j hd
    rw [hb,hz,one_mul,zero_mul,sub_zero] at hh
    have hn:(C.unorm j 0+C.unorm j 2)*C.vnorm j 1=C.vnorm j 1:=by
      simp [Params.f,he0] at hh
      field_simp [ha] at hh
      exact hh
    have hz':C.unorm j 2*C.vnorm j 1=0:=by rw [C.unorm_zero j hd] at hn;linear_combination hn
    exact mul_ne_zero (C.unorm_nz j hd 2) (C.vnorm_nz j hd 1) hz'
  have hα:C.Kmat 1 1≠0:=by
    intro hz;rw [hz,zero_mul] at hexc
    have hl0:C.Kmat 1 2=0:=(mul_eq_zero.mp hexc.symm).resolve_right (he.1.2 1)
    have hh:=C.primary_cross_one hT ha ha1 j (hd.2 1)
    rw [hz,hl0,zero_mul,zero_mul,sub_zero,mul_zero] at hh
    exact mul_ne_zero (hd.1 0) (hd.2 2) hh.symm
  have hl':C.Kmat 1 2≠0:=by
    intro hz;rw [hz,zero_mul] at hexc
    exact mul_ne_zero hα (he.1.2 2) hexc
  have hc:C.Kmat 1 0≠0:=by
    intro hz
    rw [hz,mul_zero] at hexin
    have hα':C.Kmat 1 1= -1:=by
      have hh:1+C.Kmat 1 1=0:=(mul_eq_zero.mp hexin).resolve_right (he.1.2 0)
      linear_combination hh
    have hh:=C.primary_incoming_one hT ha ha1 j (hd.2 1)
    rw [hz,hα'] at hh
    simp only [add_neg_cancel,zero_mul,zero_sub,mul_zero] at hh
    have h0:-(C.P.d*C.uvec j 2/C.P.a)=0:=(mul_eq_zero.mp hh).resolve_right (hd.2 0)
    have hd0:C.P.d=0:=(mul_eq_zero.mp ((div_eq_zero_iff.mp (neg_eq_zero.mp h0)).resolve_right ha)).resolve_right (hd.1 2)
    exact matching0_no_primary_shears_forbidden C hT ha ha1 j k hd hm hd0 he0
  have hf1:C.P.f (C.uvec k) 1=0:=missing_primary_incoming C hT ha ha1 k 1 0 (by decide) hm.2.1 (hm.2.2 1 (by decide)) hc
  have hd':C.P.d≠0:=by
    intro hz
    have h0:C.uvec k 1/C.P.a=0:=by simpa [Params.f,hm.1.1,hz] using hf1
    exact div_ne_zero (hm.1.2 1 (by decide)) ha h0
  have hα1:1+C.Kmat 1 1≠0:=by
    intro hz;rw [hz,zero_mul] at hexin
    exact mul_ne_zero (he.1.2 1) hc hexin.symm
  exact ⟨he0,hb,hd',hα,hk,hl',hc,hα1⟩

theorem second_curve_ready (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k l:Fin 9)
    (hd:C.dense j) (hm:C.matching k 0) (he:C.uException l 2):SecondCurveReady C:=by
  obtain ⟨hd0,hexin,hexc⟩:=Uexception2_scalar C hT ha ha1 l he
  have hf1:C.P.f (C.uvec k) 1≠0:=by simp [Params.f,hm.1.1,hd0,ha,hm.1.2 1 (by decide)]
  have h10:C.Kmat 1 0=0:=by
    by_contra hn
    exact hf1 (missing_primary_incoming C hT ha ha1 k 1 0 (by decide) hm.2.1 (hm.2.2 1 (by decide)) hn)
  have hh:=C.primary_incoming_one hT ha ha1 j (hd.2 1)
  rw [h10,hd0,zero_mul,zero_div,sub_zero,mul_zero] at hh
  have hα:C.Kmat 1 1= -1:=by
    have hz:1+C.Kmat 1 1=0:=(mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (hd.2 0))).resolve_right (dense_primary_units C hT ha ha1 j hd).1
    linear_combination hz
  have hk:C.Kmat 1 2≠0:=by
    intro hz
    have hh:=C.n_primary_cross_one hT ha ha1 j hd
    rw [hα,hz,zero_mul,sub_zero] at hh
    simp [Params.f,hd0,C.unorm_zero j hd] at hh
    field_simp [ha] at hh
    have hz':C.unorm j 1*C.vnorm j 2=0:=by linear_combination -hh
    exact mul_ne_zero (C.unorm_nz j hd 1) (C.vnorm_nz j hd 2) hz'
  have hβ:C.Kmat 2 2≠0:=by
    intro hz;rw [hz,zero_mul] at hexc
    have hl0:C.Kmat 2 1=0:=(mul_eq_zero.mp hexc.symm).resolve_right (he.1.2 2)
    have hh:=C.primary_cross_two hT ha ha1 j (hd.2 2)
    rw [hz,hl0,zero_mul,zero_mul,sub_zero,mul_zero] at hh
    exact div_ne_zero (mul_ne_zero (hd.1 0) (hd.2 1)) ha hh.symm
  have hl':C.Kmat 2 1≠0:=by
    intro hz;rw [hz,zero_mul] at hexc
    exact mul_ne_zero hβ (he.1.2 1) hexc
  have hc:C.Kmat 2 0≠0:=by
    intro hz
    rw [hz,mul_zero] at hexin
    have hb':C.Kmat 2 2=1:=by
      have hh:1-C.Kmat 2 2=0:=(mul_eq_zero.mp hexin).resolve_right (he.1.2 0)
      linear_combination -hh
    have hh:=C.primary_incoming_two hT ha ha1 j (hd.2 2)
    rw [hz,hb'] at hh
    simp only [sub_self,zero_mul,zero_sub,mul_zero] at hh
    have h0:-(C.P.e*C.uvec j 1/C.P.a)=0:=(mul_eq_zero.mp hh).resolve_right (hd.2 0)
    have he0:C.P.e=0:=(mul_eq_zero.mp ((div_eq_zero_iff.mp (neg_eq_zero.mp h0)).resolve_right ha)).resolve_right (hd.1 1)
    exact matching0_no_primary_shears_forbidden C hT ha ha1 j k hd hm hd0 he0
  have hf2:C.P.f (C.uvec k) 2=0:=missing_primary_incoming C hT ha ha1 k 2 0 (by decide) hm.2.1 (hm.2.2 2 (by decide)) hc
  have he':C.P.e≠0:=by
    intro hz
    have h0:C.uvec k 2/C.P.a=0:=by simpa [Params.f,hm.1.1,hz] using hf2
    exact div_ne_zero (hm.1.2 2 (by decide)) ha h0
  have hβ1:1-C.Kmat 2 2≠0:=by
    intro hz;rw [hz,zero_mul] at hexin
    exact mul_ne_zero (neg_ne_zero.mpr (he.1.2 2)) hc hexin.symm
  exact ⟨hd0,hα,he',hβ,hk,hl',hc,hβ1⟩

def Chart.firstL0 (C:Chart K):K:= -C.Kmat 1 2*C.Kmat 2 1
def Chart.firstL1 (C:Chart K):K:=C.Kmat 1 1-C.Kmat 1 2*C.Kmat 2 1
def Chart.firstS0 (C:Chart K):K:=(1+C.Kmat 1 1-C.P.d*C.firstL0/C.P.a)/C.Kmat 1 0
def Chart.firstS1 (C:Chart K):K:= -C.P.d*C.firstL1/C.P.a/C.Kmat 1 0
def Chart.firstU (C:Chart K):Fin 3→Vec3 K:=firstCurveU C.P.a C.P.d C.firstL0 C.firstL1
def Chart.firstV (C:Chart K):Fin 3→Vec3 K:=firstCurveV (C.Kmat 2 1) C.firstS0 C.firstS1

def Chart.secondL0 (C:Chart K):K:= -C.Kmat 2 1*C.Kmat 1 2*C.P.a
def Chart.secondL1 (C:Chart K):K:=C.Kmat 2 2+C.Kmat 2 1*C.Kmat 1 2
def Chart.secondS0 (C:Chart K):K:=(C.Kmat 2 2-1+C.P.e*C.secondL0)/C.Kmat 2 0
def Chart.secondS1 (C:Chart K):K:= C.P.e*C.secondL1/C.Kmat 2 0
def Chart.secondU (C:Chart K):Fin 3→Vec3 K:=secondCurveU C.P.e C.secondL0 C.secondL1
def Chart.secondV (C:Chart K):Fin 3→Vec3 K:=secondCurveV C.P.a (C.Kmat 1 2) C.secondS0 C.secondS1

#print axioms first_curve_ready
#print axioms second_curve_ready
end M3Weighted233

/-! Canonical source body: Weighted233CurveMembers -/
/-! All dense labels lie in a fixed dyad curve span. The curve
parameters are independent of the selected dense label. -/
namespace M3Weighted233
open M3Foundation
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem first_curve_dense_mem (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (F:FirstCurveReady C)
    (j:Fin 9) (hd:C.dense j):C.product j∈curveSpan C.firstU C.firstV:=by
  let t:=C.unorm j 2
  let r:=C.unorm j 1
  let s:=C.vnorm j 1
  let w:=C.vnorm j 2
  let f:=C.P.f (C.unorm j) 1
  have hf:f=(r-C.P.a+C.P.d*t)/C.P.a:=by
    simp [f,r,t,Params.f,C.unorm_zero j hd,div_eq_mul_inv]
    field_simp [ha] <;>ring
  have h2:t*s=C.Kmat 2 1*(1+t)*w:=by
    have hh:=C.n_primary_cross_two hT ha ha1 j hd
    rw [F.b1] at hh
    simp [Params.f,F.e0,C.unorm_zero j hd] at hh
    field_simp [ha] at hh
    dsimp [t,s,w]
    linear_combination hh
  have h1:f*(C.Kmat 1 1*w-C.Kmat 1 2*s)=w:=C.n_primary_cross_one hT ha ha1 j hd
  have hin:(1+C.Kmat 1 1)*f-C.P.d*t/C.P.a=f*s*C.Kmat 1 0:=C.n_primary_incoming_one hT ha ha1 j hd
  have hh:=first_curve_scalar C.P.a C.P.d (C.Kmat 1 1) (C.Kmat 2 1) (C.Kmat 1 2)
    (C.Kmat 1 0) t r s w f ha F.kNZ F.cNZ (C.unorm_nz j hd 2)
    (C.vnorm_nz j hd 1) (C.vnorm_nz j hd 2) hf h2 h1 hin
  change (C.firstL0+C.firstL1*t≠0)∧(1+t≠0)∧
    r*(C.firstL0+C.firstL1*t)=(C.P.a-C.P.d*t)*(C.firstL0+C.firstL1*t)+C.P.a*t∧
    s=C.firstS0+C.firstS1*t∧w*C.Kmat 2 1*(1+t)=t*s at hh
  obtain ⟨hL,h1t,hr,hs,hw⟩:=hh
  have hU:evalQuad C.firstU t=(C.firstL0+C.firstL1*t) • C.unorm j:=by
    unfold Chart.firstU
    rw [firstCurveU_eval]
    funext i;fin_cases i
    · simp [C.unorm_zero j hd]
    · change (C.P.a-C.P.d*t)*(C.firstL0+C.firstL1*t)+C.P.a*t=(C.firstL0+C.firstL1*t)*r
      linear_combination -hr
    · change t*(C.firstL0+C.firstL1*t)=(C.firstL0+C.firstL1*t)*t
      ring
  have hV:evalQuad C.firstV t=(C.Kmat 2 1*(1+t)) • C.vnorm j:=by
    unfold Chart.firstV
    rw [firstCurveV_eval]
    funext i;fin_cases i
    · simp [C.vnorm_zero j hd]
    · change C.Kmat 2 1*(1+t)*(C.firstS0+C.firstS1*t)=C.Kmat 2 1*(1+t)*s
      rw [←hs]
    · change t*(C.firstS0+C.firstS1*t)=C.Kmat 2 1*(1+t)*w
      rw [←hs];linear_combination -hw
  rw [←normalized_product_back C j hd]
  exact Submodule.smul_mem _ _ (curve_from_projective _ _ t _ _ _ _ hL (mul_ne_zero F.kNZ h1t) hU hV)

theorem second_curve_dense_mem (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (F:SecondCurveReady C)
    (j:Fin 9) (hd:C.dense j):C.product j∈curveSpan C.secondU C.secondV:=by
  let t:=C.unorm j 1
  let r:=C.unorm j 2
  let s:=C.vnorm j 2
  let w:=C.vnorm j 1
  let f:=C.P.f (C.unorm j) 2
  have hf:f=(1+C.P.e*t+r)/C.P.a:=by rw [show f=C.P.f (C.unorm j) 2 from rfl];simp [Params.f,t,r,C.unorm_zero j hd]
  have h1:t*s=C.Kmat 1 2*(C.P.a-t)*w:=by
    have hh:=C.n_primary_cross_one hT ha ha1 j hd
    rw [F.a1] at hh
    simp [Params.f,F.d0,C.unorm_zero j hd] at hh
    field_simp [ha] at hh
    dsimp [t,s,w]
    linear_combination -hh
  have h2:f*(C.Kmat 2 2*w-C.Kmat 2 1*s)=w/C.P.a:=C.n_primary_cross_two hT ha ha1 j hd
  have hin:(1-C.Kmat 2 2)*f-C.P.e*t/C.P.a= -f*s*C.Kmat 2 0:=C.n_primary_incoming_two hT ha ha1 j hd
  have hh:=second_curve_scalar C.P.a C.P.e (C.Kmat 2 2) (C.Kmat 1 2) (C.Kmat 2 1)
    (C.Kmat 2 0) t r s w f ha F.kNZ F.cNZ (C.unorm_nz j hd 1)
    (C.vnorm_nz j hd 2) (C.vnorm_nz j hd 1) hf h1 h2 hin
  change (C.secondL0+C.secondL1*t≠0)∧(C.P.a-t≠0)∧
    r*(C.secondL0+C.secondL1*t)=(-1-C.P.e*t)*(C.secondL0+C.secondL1*t)+t∧
    s=C.secondS0+C.secondS1*t∧w*C.Kmat 1 2*(C.P.a-t)=t*s at hh
  obtain ⟨hL,hat,hr,hs,hw⟩:=hh
  have hU:evalQuad C.secondU t=(C.secondL0+C.secondL1*t) • C.unorm j:=by
    unfold Chart.secondU
    rw [secondCurveU_eval]
    funext i;fin_cases i
    · simp [C.unorm_zero j hd]
    · change t*(C.secondL0+C.secondL1*t)=(C.secondL0+C.secondL1*t)*t
      ring
    · change (-1-C.P.e*t)*(C.secondL0+C.secondL1*t)+t=(C.secondL0+C.secondL1*t)*r
      linear_combination -hr
  have hV:evalQuad C.secondV t=(C.Kmat 1 2*(C.P.a-t)) • C.vnorm j:=by
    unfold Chart.secondV
    rw [secondCurveV_eval]
    funext i;fin_cases i
    · simp [C.vnorm_zero j hd]
    · change t*(C.secondS0+C.secondS1*t)=C.Kmat 1 2*(C.P.a-t)*w
      rw [←hs];linear_combination -hw
    · change C.Kmat 1 2*(C.P.a-t)*(C.secondS0+C.secondS1*t)=C.Kmat 1 2*(C.P.a-t)*s
      rw [←hs]
  rw [←normalized_product_back C j hd]
  exact Submodule.smul_mem _ _ (curve_from_projective _ _ t _ _ _ _ hL (mul_ne_zero F.kNZ hat) hU hV)

theorem curve_label_count (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0)
    (ha1:1+C.P.a≠0) (U V:Fin 3→Vec3 K) (G:Finset (Fin 9))
    (hG:∀j∈G,C.product j∈curveSpan U V):
    G.card≤Module.finrank K (curveSpan U V):=by
  have hli:LinearIndependent K (fun j:{i // i∈G}=>C.product j):=
    (products_independent C hT ha ha1).comp Subtype.val Subtype.val_injective
  have hh:=independent_curve_card_le U V _ hli (fun j:{i // i∈G}=>hG j.val j.property)
  simpa [Fintype.card_coe] using hh

#print axioms first_curve_dense_mem
#print axioms second_curve_dense_mem
#print axioms curve_label_count
end M3Weighted233

/-! Canonical source body: Weighted233CurveEndpoints -/
/-! The curve root is the actual exceptional singleton product;
 its leading dyad is the actual matching-zero product. Neither
 endpoint is a fictitious generic direction. -/
namespace M3Weighted233
open M3Foundation
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem first_curve_root_mem (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (F:FirstCurveReady C)
    (hL:C.firstL1≠0) (j:Fin 9) (he:C.uException j 1):
    C.product j∈curveSpan C.firstU C.firstV:=by
  let t:= -C.firstL0/C.firstL1
  let s:=C.firstS0+C.firstS1*t
  have hL0:C.firstL0≠0:=mul_ne_zero (neg_ne_zero.mpr F.lNZ) F.kNZ
  have ht:t≠0:=div_ne_zero (neg_ne_zero.mpr hL0) hL
  have hroot:C.firstL0+C.firstL1*t=0:=by dsimp [t];field_simp [hL] <;>ring
  have hrel:C.Kmat 1 1*t=C.Kmat 1 2*C.Kmat 2 1*(1+t):=by
    simp [Chart.firstL0,Chart.firstL1] at hroot
    linear_combination hroot
  have h1t:1+t≠0:=by
    intro hz;rw [hz,mul_zero] at hrel
    exact mul_ne_zero F.αNZ ht hrel
  have hs:s=(1+C.Kmat 1 1)/C.Kmat 1 0:=by
    dsimp [s,Chart.firstS0,Chart.firstS1]
    field_simp [ha,F.cNZ]
    linear_combination -C.P.d*hroot
  obtain ⟨_,hin,hcross⟩:=Uexception1_scalar C hT ha ha1 j he
  have hsv:s*C.vvec j 0=C.vvec j 1:=by
    rw [hs];field_simp [F.cNZ]
    linear_combination hin
  have htw:t*s*C.vvec j 0=C.Kmat 2 1*(1+t)*C.vvec j 2:=by
    apply mul_left_cancel₀ F.αNZ
    calc
      _=C.Kmat 1 1*t*(s*C.vvec j 0):=by ring
      _=C.Kmat 1 2*C.Kmat 2 1*(1+t)*C.vvec j 1:=by rw [hrel,hsv]
      _=C.Kmat 2 1*(1+t)*(C.Kmat 1 2*C.vvec j 1):=by ring
      _=_:=by rw [←hcross] <;>ring
  let c:=C.P.a*t/C.uvec j 1
  let d:=C.Kmat 2 1*(1+t)/C.vvec j 0
  have hc:c≠0:=div_ne_zero (mul_ne_zero ha ht) he.1.1.1
  have hd:d≠0:=div_ne_zero (mul_ne_zero F.kNZ h1t) (he.1.2 0)
  have hU:evalQuad C.firstU t=c • C.uvec j:=by
    unfold Chart.firstU
    rw [firstCurveU_eval,hroot]
    funext i;fin_cases i
    · simp [he.1.1.2 0 (by decide)]
    · simp [c,smul_eq_mul,div_mul_cancel₀ _ he.1.1.1]
    · simp [he.1.1.2 2 (by decide)]
  have hV:evalQuad C.firstV t=d • C.vvec j:=by
    unfold Chart.firstV
    rw [firstCurveV_eval]
    funext i;fin_cases i
    · simp [d,smul_eq_mul,div_mul_cancel₀ _ (he.1.2 0)]
    · change C.Kmat 2 1*(1+t)*s=d*C.vvec j 1
      rw [←hsv]
      dsimp [d]
      field_simp [he.1.2 0] <;>ring
    · change t*s=d*C.vvec j 2
      dsimp [d]
      field_simp [he.1.2 0]
      linear_combination htw
  exact curve_from_projective _ _ t _ _ c d hc hd hU hV

theorem second_curve_root_mem (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (F:SecondCurveReady C)
    (hL:C.secondL1≠0) (j:Fin 9) (he:C.uException j 2):
    C.product j∈curveSpan C.secondU C.secondV:=by
  let t:= -C.secondL0/C.secondL1
  let s:=C.secondS0+C.secondS1*t
  have hL0:C.secondL0≠0:=mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr F.lNZ) F.kNZ) ha
  have ht:t≠0:=div_ne_zero (neg_ne_zero.mpr hL0) hL
  have hroot:C.secondL0+C.secondL1*t=0:=by dsimp [t];field_simp [hL] <;>ring
  have hrel:C.Kmat 2 2*t=C.Kmat 2 1*C.Kmat 1 2*(C.P.a-t):=by
    simp [Chart.secondL0,Chart.secondL1] at hroot
    linear_combination hroot
  have hat:C.P.a-t≠0:=by
    intro hz;rw [hz,mul_zero] at hrel
    exact mul_ne_zero F.βNZ ht hrel
  have hs:s=(C.Kmat 2 2-1)/C.Kmat 2 0:=by
    dsimp [s,Chart.secondS0,Chart.secondS1]
    field_simp [F.cNZ]
    linear_combination C.P.e*hroot
  obtain ⟨_,hin,hcross⟩:=Uexception2_scalar C hT ha ha1 j he
  have hsv:s*C.vvec j 0=C.vvec j 2:=by
    rw [hs];field_simp [F.cNZ]
    linear_combination -hin
  have htw:t*s*C.vvec j 0=C.Kmat 1 2*(C.P.a-t)*C.vvec j 1:=by
    apply mul_left_cancel₀ F.βNZ
    calc
      _=C.Kmat 2 2*t*(s*C.vvec j 0):=by ring
      _=C.Kmat 2 1*C.Kmat 1 2*(C.P.a-t)*C.vvec j 2:=by rw [hrel,hsv]
      _=C.Kmat 1 2*(C.P.a-t)*(C.Kmat 2 1*C.vvec j 2):=by ring
      _=_:=by rw [←hcross] <;>ring
  let c:=t/C.uvec j 2
  let d:=C.Kmat 1 2*(C.P.a-t)/C.vvec j 0
  have hc:c≠0:=div_ne_zero ht he.1.1.1
  have hd:d≠0:=div_ne_zero (mul_ne_zero F.kNZ hat) (he.1.2 0)
  have hU:evalQuad C.secondU t=c • C.uvec j:=by
    unfold Chart.secondU
    rw [secondCurveU_eval,hroot]
    funext i;fin_cases i
    · simp [he.1.1.2 0 (by decide)]
    · simp [he.1.1.2 1 (by decide)]
    · simp [c,smul_eq_mul,div_mul_cancel₀ _ he.1.1.1]
  have hV:evalQuad C.secondV t=d • C.vvec j:=by
    unfold Chart.secondV
    rw [secondCurveV_eval]
    funext i;fin_cases i
    · simp [d,smul_eq_mul,div_mul_cancel₀ _ (he.1.2 0)]
    · change t*s=d*C.vvec j 1
      dsimp [d]
      field_simp [he.1.2 0]
      linear_combination htw
    · change C.Kmat 1 2*(C.P.a-t)*s=d*C.vvec j 2
      rw [←hsv]
      dsimp [d]
      field_simp [he.1.2 0] <;>ring
  exact curve_from_projective _ _ t _ _ c d hc hd hU hV

theorem first_curve_lead_mem (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (F:FirstCurveReady C)
    (hL:C.firstL1≠0) (j:Fin 9) (hm:C.matching j 0):
    C.product j∈curveSpan C.firstU C.firstV:=by
  have hf1:=missing_primary_incoming C hT ha ha1 j 1 0 (by decide) hm.2.1 (hm.2.2 1 (by decide)) F.cNZ
  have hu1:C.uvec j 1= -C.P.d*C.uvec j 2:=by
    simp [Params.f,hm.1.1] at hf1
    field_simp [ha] at hf1
    linear_combination hf1
  have hf2:C.P.f (C.uvec j) 2≠0:=by simp [Params.f,hm.1.1,F.e0,ha,hm.1.2 2 (by decide)]
  have hv1:C.vvec j 1=C.Kmat 2 1*C.vvec j 2:=by
    have hh:=C.primary_cross_two hT ha ha1 j (hm.2.2 2 (by decide))
    rw [hm.1.1,F.b1,one_mul,zero_mul,zero_div] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hf2)
  have hS:C.firstS1≠0:=div_ne_zero (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr F.dNZ) hL) ha) F.cNZ
  let c:=C.firstL1/C.uvec j 2
  let d:=C.firstS1/C.vvec j 2
  have hc:c≠0:=div_ne_zero hL (hm.1.2 2 (by decide))
  have hd:d≠0:=div_ne_zero hS (hm.2.2 2 (by decide))
  have hU:C.firstU 2=c • C.uvec j:=by
    funext i;fin_cases i
    · simp [Chart.firstU,firstCurveU,c,hm.1.1]
    · change -C.P.d*C.firstL1=c*C.uvec j 1
      rw [hu1];dsimp [c];field_simp [hm.1.2 2 (by decide)] <;>ring
    · simp [Chart.firstU,firstCurveU,c,smul_eq_mul,div_mul_cancel₀ _ (hm.1.2 2 (by decide))]
  have hV:C.firstV 2=d • C.vvec j:=by
    funext i;fin_cases i
    · simp [Chart.firstV,firstCurveV,d,hm.2.1]
    · change C.Kmat 2 1*C.firstS1=d*C.vvec j 1
      rw [hv1];dsimp [d];field_simp [hm.2.2 2 (by decide)] <;>ring
    · simp [Chart.firstV,firstCurveV,d,smul_eq_mul,div_mul_cancel₀ _ (hm.2.2 2 (by decide))]
  exact curve_lead_from_projective _ _ _ _ c d hc hd hU hV

theorem second_curve_lead_mem (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (F:SecondCurveReady C)
    (hL:C.secondL1≠0) (j:Fin 9) (hm:C.matching j 0):
    C.product j∈curveSpan C.secondU C.secondV:=by
  have hf2:=missing_primary_incoming C hT ha ha1 j 2 0 (by decide) hm.2.1 (hm.2.2 2 (by decide)) F.cNZ
  have hu2:C.uvec j 2= -C.P.e*C.uvec j 1:=by
    simp [Params.f,hm.1.1] at hf2
    have hz:=hf2.resolve_right ha
    linear_combination hz
  have hf1:C.P.f (C.uvec j) 1≠0:=by simp [Params.f,hm.1.1,F.d0,ha,hm.1.2 1 (by decide)]
  have hv2:C.vvec j 2= -C.Kmat 1 2*C.vvec j 1:=by
    have hh:=C.primary_cross_one hT ha ha1 j (hm.2.2 1 (by decide))
    rw [hm.1.1,F.a1,zero_mul] at hh
    have h0:(-1:K)*C.vvec j 2-C.Kmat 1 2*C.vvec j 1=0:=(mul_eq_zero.mp hh).resolve_left hf1
    linear_combination -h0
  have hS:C.secondS1≠0:=div_ne_zero (mul_ne_zero F.eNZ hL) F.cNZ
  let c:=C.secondL1/C.uvec j 1
  let d:=C.secondS1/C.vvec j 1
  have hc:c≠0:=div_ne_zero hL (hm.1.2 1 (by decide))
  have hd:d≠0:=div_ne_zero hS (hm.2.2 1 (by decide))
  have hU:C.secondU 2=c • C.uvec j:=by
    funext i;fin_cases i
    · simp [Chart.secondU,secondCurveU,c,hm.1.1]
    · simp [Chart.secondU,secondCurveU,c,smul_eq_mul,div_mul_cancel₀ _ (hm.1.2 1 (by decide))]
    · change -C.P.e*C.secondL1=c*C.uvec j 2
      rw [hu2];dsimp [c];field_simp [hm.1.2 1 (by decide)] <;>ring
  have hV:C.secondV 2=d • C.vvec j:=by
    funext i;fin_cases i
    · simp [Chart.secondV,secondCurveV,d,hm.2.1]
    · simp [Chart.secondV,secondCurveV,d,smul_eq_mul,div_mul_cancel₀ _ (hm.2.2 1 (by decide))]
    · change -C.Kmat 1 2*C.secondS1=d*C.vvec j 2
      rw [hv2];dsimp [d];field_simp [hm.2.2 1 (by decide)] <;>ring
  exact curve_lead_from_projective _ _ _ _ c d hc hd hU hV

#print axioms first_curve_root_mem
#print axioms second_curve_root_mem
#print axioms first_curve_lead_mem
#print axioms second_curve_lead_mem
end M3Weighted233

/-! Canonical source body: Weighted233CurveTerminal -/
/-! Four independent dense products plus the actual root and leading
dyad give six vectors in the five-dimensional coefficient span.
If the linear polynomial is constant, the span is only three. -/
namespace M3Weighted233
open M3Foundation
open scoped Classical
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem curve_six_labels (C:Chart K) (j k:Fin 9) (h:Fin 3)
    (hD:C.Dset.card=4) (hm:C.matching j 0) (he:C.uException k h):
    (insert j (insert k C.Dset)).card=6:=by
  have hj:j∉C.Dset:=by intro hj;exact (Finset.mem_filter.mp hj).2.1 0 hm.1.1
  have hk:k∉C.Dset:=by intro hk;exact denseVec_not_singleton (Finset.mem_filter.mp hk).2.1 he.1.1
  have hne:j≠k:=by intro h;subst k;exact he.1.2 0 hm.2.1
  rw [Finset.card_insert_of_notMem (by simp [hj,hne]),Finset.card_insert_of_notMem hk,hD]

theorem first_curve_forbidden (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k l:Fin 9)
    (hd:C.dense j) (hm:C.matching k 0) (he:C.uException l 1)
    (hD:C.Dset.card=4):False:=by
  have F:=first_curve_ready C hT ha ha1 j k l hd hm he
  by_cases hL:C.firstL1=0
  · have hS:C.firstS1=0:=by simp [Chart.firstS1,hL]
    have hU:C.firstU 2=0:=by funext i;fin_cases i <;>simp [Chart.firstU,firstCurveU,hL]
    have hV:C.firstV 2=0:=by funext i;fin_cases i <;>simp [Chart.firstV,firstCurveV,hS]
    have hcap:=curve_affine_dim C.firstU C.firstV hU hV
    have hct:=curve_label_count C hT ha ha1 C.firstU C.firstV C.Dset
      (fun i hi=>first_curve_dense_mem C hT ha ha1 F i (Finset.mem_filter.mp hi).2)
    omega
  · have hroot:=first_curve_root_mem C hT ha ha1 F hL l he
    have hlead:=first_curve_lead_mem C hT ha ha1 F hL k hm
    let G:=insert k (insert l C.Dset)
    have hG:G.card=6:=curve_six_labels C k l 1 hD hm he
    have hct:=curve_label_count C hT ha ha1 C.firstU C.firstV G (by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact hlead
      · rcases Finset.mem_insert.mp hi with rfl|hi
        · exact hroot
        · exact first_curve_dense_mem C hT ha ha1 F i (Finset.mem_filter.mp hi).2)
    have hcap:=curve_dim C.firstU C.firstV
    omega

theorem second_curve_forbidden (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k l:Fin 9)
    (hd:C.dense j) (hm:C.matching k 0) (he:C.uException l 2)
    (hD:C.Dset.card=4):False:=by
  have F:=second_curve_ready C hT ha ha1 j k l hd hm he
  by_cases hL:C.secondL1=0
  · have hS:C.secondS1=0:=by simp [Chart.secondS1,hL]
    have hU:C.secondU 2=0:=by funext i;fin_cases i <;>simp [Chart.secondU,secondCurveU,hL]
    have hV:C.secondV 2=0:=by funext i;fin_cases i <;>simp [Chart.secondV,secondCurveV,hS]
    have hcap:=curve_affine_dim C.secondU C.secondV hU hV
    have hct:=curve_label_count C hT ha ha1 C.secondU C.secondV C.Dset
      (fun i hi=>second_curve_dense_mem C hT ha ha1 F i (Finset.mem_filter.mp hi).2)
    omega
  · have hroot:=second_curve_root_mem C hT ha ha1 F hL l he
    have hlead:=second_curve_lead_mem C hT ha ha1 F hL k hm
    let G:=insert k (insert l C.Dset)
    have hG:G.card=6:=curve_six_labels C k l 2 hD hm he
    have hct:=curve_label_count C hT ha ha1 C.secondU C.secondV G (by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact hlead
      · rcases Finset.mem_insert.mp hi with rfl|hi
        · exact hroot
        · exact second_curve_dense_mem C hT ha ha1 F i (Finset.mem_filter.mp hi).2)
    have hcap:=curve_dim C.secondU C.secondV
    omega

#print axioms first_curve_forbidden
#print axioms second_curve_forbidden
end M3Weighted233

/-! Canonical source body: Weighted233FourExceptions -/

/-! Four exceptional stars force a unique dense projective product.
The incoming equations fix one normalized coordinate in each bank;
the cross equations then fix the other coordinates. -/
namespace M3Weighted233
open M3Foundation
open scoped Classical
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem twoU_exception_ratios (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k:Fin 9)
    (h1:C.uException j 1) (h2:C.uException k 2):
    C.P.d=0∧C.P.e=0∧
    C.Kmat 1 2*C.Kmat 0 1=C.Kmat 1 1*C.Kmat 0 2∧
    C.Kmat 2 1*C.Kmat 0 2=C.Kmat 2 2*C.Kmat 0 1∧
    C.Kmat 1 2*C.Kmat 2 1=C.Kmat 1 1*C.Kmat 2 2:=by
  obtain ⟨he,_,h1c⟩:=Uexception1_scalar C hT ha ha1 j h1
  obtain ⟨hd,_,h2c⟩:=Uexception2_scalar C hT ha ha1 k h2
  obtain ⟨h01,h02,hr1⟩:=uException_zero_row C hT ha ha1 j 1 h1
  obtain ⟨_,_,hr2⟩:=uException_zero_row C hT ha ha1 k 2 h2
  have hc1:C.Kmat 1 2*C.Kmat 0 1=C.Kmat 1 1*C.Kmat 0 2:=by
    apply mul_right_cancel₀ (h1.1.2 1)
    linear_combination -C.Kmat 0 1*h1c-C.Kmat 1 1*hr1
  have hc2:C.Kmat 2 1*C.Kmat 0 2=C.Kmat 2 2*C.Kmat 0 1:=by
    apply mul_right_cancel₀ (h2.1.2 2)
    linear_combination -C.Kmat 0 2*h2c+C.Kmat 2 2*hr2
  have hp:C.Kmat 1 2*C.Kmat 2 1=C.Kmat 1 1*C.Kmat 2 2:=by
    apply mul_right_cancel₀ (mul_ne_zero h01 h02)
    calc
      _=(C.Kmat 1 2*C.Kmat 0 1)*(C.Kmat 2 1*C.Kmat 0 2):=by ring
      _=_:=by rw [hc1,hc2] <;>ring
  exact ⟨hd,he,hc1,hc2,hp⟩

theorem twoV_exception_ratios (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k:Fin 9)
    (h1:C.vException j 1) (h2:C.vException k 2):
    C.P.b=0∧C.P.c=0∧
    C.Kmirror 1 2*C.Kmirror 0 1=C.Kmirror 1 1*C.Kmirror 0 2∧
    C.Kmirror 2 1*C.Kmirror 0 2=C.Kmirror 2 2*C.Kmirror 0 1∧
    C.Kmirror 1 2*C.Kmirror 2 1=C.Kmirror 1 1*C.Kmirror 2 2:=by
  obtain ⟨hc,_,h1c⟩:=Vexception1_scalar C hT ha ha1 j h1
  obtain ⟨hb,_,h2c⟩:=Vexception2_scalar C hT ha ha1 k h2
  obtain ⟨h01,h02,hr1⟩:=vException_zero_row C hT ha ha1 j 1 h1
  obtain ⟨_,_,hr2⟩:=vException_zero_row C hT ha ha1 k 2 h2
  have hc1:C.Kmirror 1 2*C.Kmirror 0 1=C.Kmirror 1 1*C.Kmirror 0 2:=by
    apply mul_right_cancel₀ (h1.1.1 1)
    linear_combination C.Kmirror 0 1*h1c-C.Kmirror 1 1*hr1
  have hc2:C.Kmirror 2 1*C.Kmirror 0 2=C.Kmirror 2 2*C.Kmirror 0 1:=by
    apply mul_right_cancel₀ (h2.1.1 2)
    linear_combination C.Kmirror 0 2*h2c+C.Kmirror 2 2*hr2
  have hp:C.Kmirror 1 2*C.Kmirror 2 1=C.Kmirror 1 1*C.Kmirror 2 2:=by
    apply mul_right_cancel₀ (mul_ne_zero h01 h02)
    calc
      _=(C.Kmirror 1 2*C.Kmirror 0 1)*(C.Kmirror 2 1*C.Kmirror 0 2):=by ring
      _=_:=by rw [hc1,hc2] <;>ring
  exact ⟨hb,hc,hc1,hc2,hp⟩

theorem normalized_f_units (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j):
    C.P.f (C.unorm j) 1≠0∧C.P.f (C.unorm j) 2≠0:=by
  obtain ⟨h1,h2⟩:=dense_primary_units C hT ha ha1 j hd
  rw [normalized_f,normalized_f]
  exact ⟨div_ne_zero h1 (hd.1 0),div_ne_zero h2 (hd.1 0)⟩
theorem normalized_g_units (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j):
    C.P.g (C.vnorm j) 1≠0∧C.P.g (C.vnorm j) 2≠0:=by
  obtain ⟨h1,h2⟩:=dense_mirror_units C hT ha ha1 j hd
  rw [normalized_g,normalized_g]
  exact ⟨div_ne_zero h1 (hd.2 0),div_ne_zero h2 (hd.2 0)⟩

theorem ratio_equal_both (a b x y x' y':K) (ha:a≠0) (hb:b≠0)
    (h:a*x=b*y) (h':a*x'=b*y') (he:x=x'∨y=y'):x=x'∧y=y':=by
  rcases he with he|he
  · subst x'
    exact ⟨rfl,mul_left_cancel₀ hb (h.symm.trans h')⟩
  · subst y'
    exact ⟨mul_left_cancel₀ ha (h.trans h'.symm),rfl⟩

theorem four_exceptions_dense_unique (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (u1 u2 v1 v2 j k:Fin 9)
    (hU1:C.uException u1 1) (hU2:C.uException u2 2)
    (hV1:C.vException v1 1) (hV2:C.vException v2 2)
    (hj:C.dense j) (hk:C.dense k):j=k:=by
  obtain ⟨hd0,he0,hc1,hc2,hp⟩:=twoU_exception_ratios C hT ha ha1 u1 u2 hU1 hU2
  obtain ⟨hb0,hc0,hq1,hq2,hq⟩:=twoV_exception_ratios C hT ha ha1 v1 v2 hV1 hV2
  obtain ⟨hK01,hK02,_⟩:=uException_zero_row C hT ha ha1 u1 1 hU1
  obtain ⟨hQ01,hQ02,_⟩:=vException_zero_row C hT ha ha1 v1 1 hV1
  have hK12:C.Kmat 1 2≠0:=by
    intro hz
    rw [hz,zero_mul] at hc1
    have hz':C.Kmat 1 1=0:=(mul_eq_zero.mp hc1.symm).resolve_right hK02
    have hh:=C.n_primary_cross_one hT ha ha1 j hj
    rw [hz,hz',zero_mul,zero_mul,sub_zero,mul_zero] at hh
    exact C.vnorm_nz j hj 2 hh.symm
  have hK21:C.Kmat 2 1≠0:=by
    intro hz
    rw [hz,zero_mul] at hc2
    have hz':C.Kmat 2 2=0:=(mul_eq_zero.mp hc2.symm).resolve_right hK01
    have hh:=C.n_primary_cross_two hT ha ha1 j hj
    rw [hz,hz',zero_mul,zero_mul,sub_zero,mul_zero] at hh
    exact div_ne_zero (C.vnorm_nz j hj 1) ha hh.symm
  have hQ12:C.Kmirror 1 2≠0:=by
    intro hz
    rw [hz,zero_mul] at hq1
    have hz':C.Kmirror 1 1=0:=(mul_eq_zero.mp hq1.symm).resolve_right hQ02
    have hh:=C.n_mirror_cross_one hT ha ha1 j hj
    rw [hz,hz',zero_mul,zero_mul,sub_zero,mul_zero] at hh
    exact div_ne_zero (C.unorm_nz j hj 2) ha hh.symm
  have hQ21:C.Kmirror 2 1≠0:=by
    intro hz
    rw [hz,zero_mul] at hq2
    have hz':C.Kmirror 2 2=0:=(mul_eq_zero.mp hq2.symm).resolve_right hQ01
    have hh:=C.n_mirror_cross_two hT ha ha1 j hj
    rw [hz,hz',zero_mul,zero_mul,sub_zero,mul_zero] at hh
    exact C.unorm_nz j hj 1 hh.symm
  obtain ⟨hf1j,hf2j⟩:=normalized_f_units C hT ha ha1 j hj
  obtain ⟨hf1k,hf2k⟩:=normalized_f_units C hT ha ha1 k hk
  obtain ⟨hg1j,hg2j⟩:=normalized_g_units C hT ha ha1 j hj
  obtain ⟨hg1k,hg2k⟩:=normalized_g_units C hT ha ha1 k hk
  have hvfix:C.vnorm j 1=C.vnorm k 1∨C.vnorm j 2=C.vnorm k 2:=by
    by_cases hα:C.Kmat 1 1= -1
    · have hβ:C.Kmat 2 2≠1:=by
        intro hβ
        apply dense_neutral_primary C hT ha ha1 j hj hd0 he0 hα hβ
        rw [hp,hα,hβ,mul_one]
      right
      have hh:=C.n_primary_incoming_two hT ha ha1 j hj
      have hh':=C.n_primary_incoming_two hT ha ha1 k hk
      rw [he0,zero_mul,zero_div,sub_zero] at hh hh'
      have hA:1-C.Kmat 2 2= -C.vnorm j 2*C.Kmat 2 0:=by
        apply mul_left_cancel₀ hf2j;linear_combination hh
      have hB:1-C.Kmat 2 2= -C.vnorm k 2*C.Kmat 2 0:=by
        apply mul_left_cancel₀ hf2k;linear_combination hh'
      have hK:C.Kmat 2 0≠0:=by
        intro hz;apply hβ;rw [hz,mul_zero] at hA;linear_combination -hA
      apply mul_right_cancel₀ hK
      linear_combination hA-hB
    · left
      have hh:=C.n_primary_incoming_one hT ha ha1 j hj
      have hh':=C.n_primary_incoming_one hT ha ha1 k hk
      rw [hd0,zero_mul,zero_div,sub_zero] at hh hh'
      have hA:1+C.Kmat 1 1=C.vnorm j 1*C.Kmat 1 0:=by
        apply mul_left_cancel₀ hf1j;linear_combination hh
      have hB:1+C.Kmat 1 1=C.vnorm k 1*C.Kmat 1 0:=by
        apply mul_left_cancel₀ hf1k;linear_combination hh'
      have hK:C.Kmat 1 0≠0:=by
        intro hz;apply hα;rw [hz,mul_zero] at hA;linear_combination hA
      exact mul_right_cancel₀ hK (hA.symm.trans hB)
  have hufix:C.unorm j 1=C.unorm k 1∨C.unorm j 2=C.unorm k 2:=by
    by_cases hγ:C.Kmirror 1 1=1
    · have hη:C.Kmirror 2 2≠ -1:=by
        intro hη
        apply dense_neutral_mirror C hT ha ha1 j hj hb0 hc0 hγ hη
        rw [hq,hγ,hη,one_mul]
      right
      have hh:=C.n_mirror_incoming_two hT ha ha1 j hj
      have hh':=C.n_mirror_incoming_two hT ha ha1 k hk
      rw [hc0,zero_mul,zero_div,sub_zero] at hh hh'
      have hA:1+C.Kmirror 2 2=C.unorm j 2*C.Kmirror 2 0:=by apply mul_left_cancel₀ hg2j;linear_combination hh
      have hB:1+C.Kmirror 2 2=C.unorm k 2*C.Kmirror 2 0:=by apply mul_left_cancel₀ hg2k;linear_combination hh'
      have hK:C.Kmirror 2 0≠0:=by intro hz;apply hη;rw [hz,mul_zero] at hA;linear_combination hA
      exact mul_right_cancel₀ hK (hA.symm.trans hB)
    · left
      have hh:=C.n_mirror_incoming_one hT ha ha1 j hj
      have hh':=C.n_mirror_incoming_one hT ha ha1 k hk
      rw [hb0,zero_mul,zero_div,sub_zero] at hh hh'
      have hA:1-C.Kmirror 1 1= -C.unorm j 1*C.Kmirror 1 0:=by apply mul_left_cancel₀ hg1j;linear_combination hh
      have hB:1-C.Kmirror 1 1= -C.unorm k 1*C.Kmirror 1 0:=by apply mul_left_cancel₀ hg1k;linear_combination hh'
      have hK:C.Kmirror 1 0≠0:=by intro hz;apply hγ;rw [hz,mul_zero] at hA;linear_combination -hA
      apply mul_right_cancel₀ hK;linear_combination hA-hB
  have hVall:C.vnorm j 1=C.vnorm k 1∧C.vnorm j 2=C.vnorm k 2:=by
    rcases hufix with h|h
    · let f:=C.P.f (C.unorm j) 1
      have hf:C.P.f (C.unorm k) 1=f:=by simp [f,Params.f,hd0,C.unorm_zero j hj,C.unorm_zero k hk,h]
      have h1:=C.n_primary_cross_one hT ha ha1 j hj
      change f*(C.Kmat 1 1*C.vnorm j 2-C.Kmat 1 2*C.vnorm j 1)=C.vnorm j 2 at h1
      have h2:=C.n_primary_cross_one hT ha ha1 k hk
      rw [hf] at h2
      have h1':(f*C.Kmat 1 2)*C.vnorm j 1=(f*C.Kmat 1 1-1)*C.vnorm j 2:=by linear_combination -h1
      have h2':(f*C.Kmat 1 2)*C.vnorm k 1=(f*C.Kmat 1 1-1)*C.vnorm k 2:=by linear_combination -h2
      have hn:f*C.Kmat 1 1-1≠0:=by
        intro hz;rw [hz,zero_mul] at h1';exact mul_ne_zero (mul_ne_zero hf1j hK12) (C.vnorm_nz j hj 1) h1'
      exact ratio_equal_both _ _ _ _ _ _ (mul_ne_zero hf1j hK12) hn h1' h2' hvfix
    · let f:=C.P.f (C.unorm j) 2
      have hf:C.P.f (C.unorm k) 2=f:=by simp [f,Params.f,he0,C.unorm_zero j hj,C.unorm_zero k hk,h]
      have h1:=C.n_primary_cross_two hT ha ha1 j hj
      change f*(C.Kmat 2 2*C.vnorm j 1-C.Kmat 2 1*C.vnorm j 2)=C.vnorm j 1/C.P.a at h1
      have h2:=C.n_primary_cross_two hT ha ha1 k hk
      rw [hf] at h2
      have h1':(f*C.Kmat 2 2-(C.P.a)⁻¹)*C.vnorm j 1=(f*C.Kmat 2 1)*C.vnorm j 2:=by rw [div_eq_mul_inv] at h1;linear_combination h1
      have h2':(f*C.Kmat 2 2-(C.P.a)⁻¹)*C.vnorm k 1=(f*C.Kmat 2 1)*C.vnorm k 2:=by rw [div_eq_mul_inv] at h2;linear_combination h2
      have hn:f*C.Kmat 2 2-(C.P.a)⁻¹≠0:=by
        intro hz;rw [hz,zero_mul] at h1';exact mul_ne_zero (mul_ne_zero hf2j hK21) (C.vnorm_nz j hj 2) h1'.symm
      exact ratio_equal_both _ _ _ _ _ _ hn (mul_ne_zero hf2j hK21) h1' h2' hvfix
  have hV:C.vnorm j=C.vnorm k:=by
    funext i;fin_cases i
    · change C.vnorm j 0=C.vnorm k 0
      rw [C.vnorm_zero j hj,C.vnorm_zero k hk]
    · exact hVall.1
    · exact hVall.2
  let g:=C.P.g (C.vnorm j) 1
  have hqj:=C.n_mirror_cross_one hT ha ha1 j hj
  have hqk:=C.n_mirror_cross_one hT ha ha1 k hk
  change g*(C.Kmirror 1 2*C.unorm j 1-C.Kmirror 1 1*C.unorm j 2)=C.unorm j 2/C.P.a at hqj
  rw [←hV] at hqk
  rw [div_eq_mul_inv] at hqj hqk
  have hqj':(g*C.Kmirror 1 2)*C.unorm j 1=(g*C.Kmirror 1 1+(C.P.a)⁻¹)*C.unorm j 2:=by linear_combination hqj
  have hqk':(g*C.Kmirror 1 2)*C.unorm k 1=(g*C.Kmirror 1 1+(C.P.a)⁻¹)*C.unorm k 2:=by linear_combination hqk
  have hn:g*C.Kmirror 1 1+(C.P.a)⁻¹≠0:=by
    intro hz;rw [hz,zero_mul] at hqj';exact mul_ne_zero (mul_ne_zero hg1j hQ12) (C.unorm_nz j hj 1) hqj'
  have hUall:=ratio_equal_both _ _ _ _ _ _ (mul_ne_zero hg1j hQ12) hn hqj' hqk' hufix
  have hU:C.unorm j=C.unorm k:=by
    funext i;fin_cases i
    · change C.unorm j 0=C.unorm k 0
      rw [C.unorm_zero j hj,C.unorm_zero k hk]
    · exact hUall.1
    · exact hUall.2
  exact normalized_products_injective C hT ha ha1 j k hj hk hU hV

#print axioms twoU_exception_ratios
#print axioms twoV_exception_ratios
#print axioms four_exceptions_dense_unique
end M3Weighted233
