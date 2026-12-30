import CWeighted233Proof06
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Canonical source body: Weighted233Neutral -/
/-! All-characteristic scalar algebra of the neutral primary/mirror
lift branches. These are standalone consequences of the four
cross-multiplied off-diagonal equations plus the distinct row-zero
deltas; no matrix-rank or hidden genericity premise. -/
namespace M3Weighted233
variable {K:Type*} [Field K]

theorem neutral_primary_relation
    (a u0 u1 u2 v1 v2 R:K)
    (hu0:u0≠0) (hv1:v1≠0) (hR:R≠0)
    (h1:u1*v2=R*(u1-a*u0)*v1)
    (h2:R*u2*v1=(u0+u2)*v2) :
    u1=a*(u0+u2) := by
  have he:R*v1*(u1*u2)=R*v1*((u1-a*u0)*(u0+u2)):=by
    calc
      _=u1*(R*u2*v1):=by ring
      _=u1*((u0+u2)*v2):=by rw [h2]
      _=(u0+u2)*(u1*v2):=by ring
      _=(u0+u2)*(R*(u1-a*u0)*v1):=by rw [h1]
      _=_:=by ring
  have he':u1*u2=(u1-a*u0)*(u0+u2):=mul_left_cancel₀ (mul_ne_zero hR hv1) he
  apply mul_left_cancel₀ hu0
  linear_combination -he'

theorem neutral_mirror_relation
    (a v0 v1 v2 u1 u2 R:K)
    (hv0:v0≠0) (hu1:u1≠0) (hR:R≠0)
    (h1:v1*u2=R*(v1-v0)*u1)
    (h2:R*v2*u1=(a*v0+v2)*u2) :
    a*v1=a*v0+v2 := by
  have he:R*u1*(v1*v2)=R*u1*((v1-v0)*(a*v0+v2)):=by
    calc
      _=v1*(R*v2*u1):=by ring
      _=v1*((a*v0+v2)*u2):=by rw [h2]
      _=(a*v0+v2)*(v1*u2):=by ring
      _=(a*v0+v2)*(R*(v1-v0)*u1):=by rw [h1]
      _=_:=by ring
  have he':v1*v2=(v1-v0)*(a*v0+v2):=mul_left_cancel₀ (mul_ne_zero hR hu1) he
  apply mul_left_cancel₀ hv0
  linear_combination -he'

theorem neutral_primary_contradiction
    (a u0 u1 u2 v1 v2 R z m1 m2:K)
    (ha:a≠0) (ha1:1+a≠0) (hu0:u0≠0) (hv1:v1≠0) (hv2:v2≠0) (hR:R≠0)
    (h1:u1*v2=R*(u1-a*u0)*v1)
    (h2:R*u2*v1=(u0+u2)*v2)
    (h3:(a*u0-z)*v1=(-u0+u1/a-u2)*m1)
    (h4:(-u0-z)*v2=(-u0+u1/a-u2)*m2) : False := by
  have he:=neutral_primary_relation a u0 u1 u2 v1 v2 R hu0 hv1 hR h1 h2
  have hf:-u0+u1/a-u2=0:=by
    rw [he]; field_simp [ha]; ring
  rw [hf] at h3 h4
  simp only [mul_zero,zero_mul] at h3 h4
  have h3':a*u0-z=0:= (mul_eq_zero.mp h3).resolve_right hv1
  have h4':-u0-z=0:= (mul_eq_zero.mp h4).resolve_right hv2
  apply (mul_ne_zero ha1 hu0)
  linear_combination h3'-h4'

theorem neutral_mirror_contradiction
    (a v0 v1 v2 u1 u2 R w m1 m2:K)
    (ha:a≠0) (ha1:1+a≠0) (hv0:v0≠0) (hu1:u1≠0) (hu2:u2≠0) (hR:R≠0)
    (h1:v1*u2=R*(v1-v0)*u1)
    (h2:R*v2*u1=(a*v0+v2)*u2)
    (h3:(v0-w)*u1=(v0-v1+v2/a)*m1)
    (h4:(-a*v0-w)*u2=(v0-v1+v2/a)*m2) : False := by
  have he:=neutral_mirror_relation a v0 v1 v2 u1 u2 R hv0 hu1 hR h1 h2
  have hh:v1=v0+v2/a:=by
    apply mul_left_cancel₀ ha
    field_simp [ha]
    linear_combination he
  have hf:v0-v1+v2/a=0:=by rw [hh]; ring
  rw [hf] at h3 h4
  simp only [mul_zero,zero_mul] at h3 h4
  have h3':v0-w=0:= (mul_eq_zero.mp h3).resolve_right hu1
  have h4':-a*v0-w=0:= (mul_eq_zero.mp h4).resolve_right hu2
  apply (mul_ne_zero ha1 hv0)
  linear_combination h3'-h4'

#print axioms neutral_primary_relation
#print axioms neutral_mirror_relation
#print axioms neutral_primary_contradiction
#print axioms neutral_mirror_contradiction
end M3Weighted233

/-! Canonical source body: Weighted233DenseBaseAlgebra -/

/-! Dense-coordinate unit and neutral contradictions are independent
of the physical exceptional-star construction. -/
namespace M3Weighted233
open M3Foundation
variable {K:Type*} [Field K]
theorem dense_primary_units (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j):
    C.P.f (C.uvec j) 1≠0∧C.P.f (C.uvec j) 2≠0:=by
  constructor
  · intro hn
    have hh:=C.primary_cross_one hT ha ha1 j (hd.2 1)
    rw [hn,zero_mul] at hh
    exact mul_ne_zero (hd.1 0) (hd.2 2) hh.symm
  · intro hn
    have hh:=C.primary_cross_two hT ha ha1 j (hd.2 2)
    rw [hn,zero_mul] at hh
    exact div_ne_zero (mul_ne_zero (hd.1 0) (hd.2 1)) ha hh.symm

theorem dense_mirror_units (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j):
    C.P.g (C.vvec j) 1≠0∧C.P.g (C.vvec j) 2≠0:=by
  constructor
  · intro hn
    have hh:=C.mirror_cross_one hT ha ha1 j (hd.1 1)
    rw [hn,zero_mul] at hh
    exact div_ne_zero (mul_ne_zero (hd.2 0) (hd.1 2)) ha hh.symm
  · intro hn
    have hh:=C.mirror_cross_two hT ha ha1 j (hd.1 2)
    rw [hn,zero_mul] at hh
    exact mul_ne_zero (hd.2 0) (hd.1 1) hh.symm

theorem dense_neutral_primary (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j)
    (hd0:C.P.d=0) (he0:C.P.e=0) (hα:C.Kmat 1 1= -1) (hβ:C.Kmat 2 2=1)
    (hprod:C.Kmat 1 2*C.Kmat 2 1= -1):False:=by
  have h1:=C.primary_cross_one hT ha ha1 j (hd.2 1)
  have h2:=C.primary_cross_two hT ha ha1 j (hd.2 2)
  rw [hα] at h1
  rw [hβ] at h2
  simp [Params.f,hd0,he0] at h1 h2
  let R:= -C.Kmat 1 2
  have hR:R≠0:=by intro hz;have he:C.Kmat 1 2=0:=neg_eq_zero.mp hz;rw [he,zero_mul] at hprod;exact neg_ne_zero.mpr one_ne_zero hprod.symm
  have hrel1:C.uvec j 1*C.vvec j 2=R*(C.uvec j 1-C.P.a*C.uvec j 0)*C.vvec j 1:=by
    field_simp [ha] at h1
    dsimp [R]
    linear_combination -h1
  have hrel2:R*C.uvec j 2*C.vvec j 1=(C.uvec j 0+C.uvec j 2)*C.vvec j 2:=by
    field_simp [ha] at h2
    dsimp [R]
    linear_combination -C.Kmat 1 2*h2-(C.uvec j 0+C.uvec j 2)*C.vvec j 2*hprod
  have h3:=primary_lift C hT ha ha1 j 0 1 (by decide)
  have h4:=primary_lift C hT ha ha1 j 0 2 (by decide)
  apply neutral_primary_contradiction C.P.a (C.uvec j 0) (C.uvec j 1) (C.uvec j 2)
    (C.vvec j 1) (C.vvec j 2) R (C.z j 0)
    ((1+C.P.a)*C.vvec j 0*C.Kmat 0 1) ((1+C.P.a)*C.vvec j 0*C.Kmat 0 2)
    ha ha1 (hd.1 0) (hd.2 1) (hd.2 2) hR hrel1 hrel2
  · simp [primaryDelta,sigma,Params.f] at h3 ⊢
    linear_combination h3
  · simp [primaryDelta,sigma,Params.f] at h4 ⊢
    linear_combination h4

theorem dense_neutral_mirror (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j)
    (hb0:C.P.b=0) (hc0:C.P.c=0) (hγ:C.Kmirror 1 1=1) (hη:C.Kmirror 2 2= -1)
    (hprod:C.Kmirror 1 2*C.Kmirror 2 1= -1):False:=by
  have h1:=C.mirror_cross_one hT ha ha1 j (hd.1 1)
  have h2:=C.mirror_cross_two hT ha ha1 j (hd.1 2)
  rw [hγ] at h1
  rw [hη] at h2
  simp [Params.g,hb0,hc0] at h1 h2
  let R:= C.Kmirror 1 2
  have hR:R≠0:=by intro hz;change C.Kmirror 1 2=0 at hz;rw [hz,zero_mul] at hprod;exact neg_ne_zero.mpr one_ne_zero hprod.symm
  have hrel1:C.vvec j 1*C.uvec j 2=R*(C.vvec j 1-C.vvec j 0)*C.uvec j 1:=by
    field_simp [ha] at h1
    dsimp [R]
    linear_combination -h1
  have hrel2:R*C.vvec j 2*C.uvec j 1=(C.P.a*C.vvec j 0+C.vvec j 2)*C.uvec j 2:=by
    field_simp [ha] at h2
    dsimp [R]
    linear_combination C.Kmirror 1 2*h2-(C.P.a*C.vvec j 0+C.vvec j 2)*C.uvec j 2*hprod
  have h3:=mirror_lift C hT ha ha1 j 0 1 (by decide)
  have h4:=mirror_lift C hT ha ha1 j 0 2 (by decide)
  apply neutral_mirror_contradiction C.P.a (C.vvec j 0) (C.vvec j 1) (C.vvec j 2)
    (C.uvec j 1) (C.uvec j 2) R (C.w j 0)
    (-(1+C.P.a)*C.uvec j 0*C.Kmirror 0 1) (-(1+C.P.a)*C.uvec j 0*C.Kmirror 0 2)
    ha ha1 (hd.2 0) (hd.1 1) (hd.1 2) hR hrel1 hrel2
  · simp [mirrorDelta,tau,Params.g] at h3 ⊢
    linear_combination h3
  · simp [mirrorDelta,tau,Params.g] at h4 ⊢
    linear_combination h4

#print axioms dense_primary_units
#print axioms dense_mirror_units
#print axioms dense_neutral_primary
#print axioms dense_neutral_mirror
end M3Weighted233

/-! Canonical source body: Weighted233DenseAlgebra -/

/-! Exact scalar consequences of a dense selector and of the four
possible exceptional stars. All divisions are by the explicit
generic-a or nonzero selector coordinates. -/
namespace M3Weighted233
open M3Foundation
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem Uexception1_scalar (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (he:C.uException j 1):
    C.P.e=0 ∧
    (1+C.Kmat 1 1)*C.vvec j 0=C.vvec j 1*C.Kmat 1 0 ∧
    C.Kmat 1 1*C.vvec j 2=C.Kmat 1 2*C.vvec j 1:=by
  have hex:=uException_index C hT ha ha1 j 1 he
  have he0:C.P.e=0:=by rcases hex with ⟨_,h⟩|⟨h,_⟩;exact h;contradiction
  have hi:=C.primary_incoming_one hT ha ha1 j (he.1.2 1)
  have hc:=C.primary_cross_one hT ha ha1 j (he.1.2 1)
  rw [he.1.1.2 2 (by decide),mul_zero,zero_div,sub_zero] at hi
  rw [he.1.1.2 0 (by decide),zero_mul] at hc
  have hn:=f_own_single_nz C.P ha _ _ he.1.1
  refine ⟨he0,?_,?_⟩
  · apply mul_left_cancel₀ hn
    linear_combination hi
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hn)

theorem Uexception2_scalar (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (he:C.uException j 2):
    C.P.d=0 ∧
    (1-C.Kmat 2 2)*C.vvec j 0= -C.vvec j 2*C.Kmat 2 0 ∧
    C.Kmat 2 2*C.vvec j 1=C.Kmat 2 1*C.vvec j 2:=by
  have hex:=uException_index C hT ha ha1 j 2 he
  have he0:C.P.d=0:=by rcases hex with ⟨h,_⟩|⟨_,h⟩;contradiction;exact h
  have hi:=C.primary_incoming_two hT ha ha1 j (he.1.2 2)
  have hc:=C.primary_cross_two hT ha ha1 j (he.1.2 2)
  rw [he.1.1.2 1 (by decide),mul_zero,zero_div,sub_zero] at hi
  rw [he.1.1.2 0 (by decide),zero_mul,zero_div] at hc
  have hn:=f_own_single_nz C.P ha _ _ he.1.1
  refine ⟨he0,?_,?_⟩
  · apply mul_left_cancel₀ hn
    linear_combination hi
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hn)

theorem Vexception1_scalar (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (he:C.vException j 1):
    C.P.c=0 ∧
    (1-C.Kmirror 1 1)*C.uvec j 0= -C.uvec j 1*C.Kmirror 1 0 ∧
    C.Kmirror 1 2*C.uvec j 1=C.Kmirror 1 1*C.uvec j 2:=by
  have hex:=vException_index C hT ha ha1 j 1 he
  have he0:C.P.c=0:=by rcases hex with ⟨_,h⟩|⟨h,_⟩;exact h;contradiction
  have hi:=C.mirror_incoming_one hT ha ha1 j (he.1.1 1)
  have hc:=C.mirror_cross_one hT ha ha1 j (he.1.1 1)
  rw [he.1.2.2 2 (by decide),mul_zero,zero_div,sub_zero] at hi
  rw [he.1.2.2 0 (by decide),zero_mul,zero_div] at hc
  have hn:=g_own_single_nz C.P ha _ _ he.1.2
  refine ⟨he0,?_,?_⟩
  · apply mul_left_cancel₀ hn
    linear_combination hi
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hn)

theorem Vexception2_scalar (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (he:C.vException j 2):
    C.P.b=0 ∧
    (1+C.Kmirror 2 2)*C.uvec j 0=C.uvec j 2*C.Kmirror 2 0 ∧
    C.Kmirror 2 1*C.uvec j 2=C.Kmirror 2 2*C.uvec j 1:=by
  have hex:=vException_index C hT ha ha1 j 2 he
  have he0:C.P.b=0:=by rcases hex with ⟨h,_⟩|⟨_,h⟩;contradiction;exact h
  have hi:=C.mirror_incoming_two hT ha ha1 j (he.1.1 2)
  have hc:=C.mirror_cross_two hT ha ha1 j (he.1.1 2)
  rw [he.1.2.2 1 (by decide),mul_zero,zero_div,sub_zero] at hi
  rw [he.1.2.2 0 (by decide),zero_mul] at hc
  have hn:=g_own_single_nz C.P ha _ _ he.1.2
  refine ⟨he0,?_,?_⟩
  · apply mul_left_cancel₀ hn
    linear_combination hi
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hn)

#print axioms Uexception1_scalar
#print axioms Uexception2_scalar
#print axioms Vexception1_scalar
#print axioms Vexception2_scalar
end M3Weighted233

/-! Canonical source body: Weighted233MatchingZeroTerminal -/

/-! Any matching-zero selector contradicts both exceptional stars
of one orientation. Two matching-zero selectors contradict even
one exceptional star, using the proved empty incoming columns. -/
namespace M3Weighted233
open M3Foundation
open scoped Classical
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem matching0_primary_neutral_product (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (k:Fin 9) (hm:C.matching k 0)
    (hd0:C.P.d=0) (he0:C.P.e=0) (hα:C.Kmat 1 1= -1) (hβ:C.Kmat 2 2=1):
    C.Kmat 1 2*C.Kmat 2 1= -1:=by
  have hf1:C.P.f (C.uvec k) 1≠0:=by
    simp [Params.f,hm.1.1,hd0,ha,hm.1.2 1 (by decide)]
  have hf2:C.P.f (C.uvec k) 2≠0:=by
    simp [Params.f,hm.1.1,he0,ha,hm.1.2 2 (by decide)]
  have h1:=C.primary_cross_one hT ha ha1 k (hm.2.2 1 (by decide))
  have h2:=C.primary_cross_two hT ha ha1 k (hm.2.2 2 (by decide))
  rw [hα,hm.1.1,zero_mul] at h1
  rw [hβ,hm.1.1,zero_mul,zero_div] at h2
  have h1':(-1:K)*C.vvec k 2-C.Kmat 1 2*C.vvec k 1=0:=(mul_eq_zero.mp h1).resolve_left hf1
  have h2':(1:K)*C.vvec k 1-C.Kmat 2 1*C.vvec k 2=0:=(mul_eq_zero.mp h2).resolve_left hf2
  apply mul_right_cancel₀ (hm.2.2 2 (by decide))
  linear_combination -h1'-C.Kmat 1 2*h2'

theorem matching0_mirror_neutral_product (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (k:Fin 9) (hm:C.matching k 0)
    (hb0:C.P.b=0) (hc0:C.P.c=0) (hγ:C.Kmirror 1 1=1) (hη:C.Kmirror 2 2= -1):
    C.Kmirror 1 2*C.Kmirror 2 1= -1:=by
  have hg1:C.P.g (C.vvec k) 1≠0:=by simp [Params.g,hm.2.1,hb0,ha,hm.2.2 1 (by decide)]
  have hg2:C.P.g (C.vvec k) 2≠0:=by simp [Params.g,hm.2.1,hc0,ha,hm.2.2 2 (by decide)]
  have h1:=C.mirror_cross_one hT ha ha1 k (hm.1.2 1 (by decide))
  have h2:=C.mirror_cross_two hT ha ha1 k (hm.1.2 2 (by decide))
  rw [hγ,hm.2.1,zero_mul,zero_div] at h1
  rw [hη,hm.2.1,zero_mul] at h2
  have h1':C.Kmirror 1 2*C.uvec k 1-(1:K)*C.uvec k 2=0:=(mul_eq_zero.mp h1).resolve_left hg1
  have h2':C.Kmirror 2 1*C.uvec k 2-(-1:K)*C.uvec k 1=0:=(mul_eq_zero.mp h2).resolve_left hg2
  apply mul_right_cancel₀ (hm.1.2 1 (by decide))
  linear_combination C.Kmirror 2 1*h1'+h2'

theorem matching0_no_primary_shears_forbidden (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k:Fin 9) (hd:C.dense j) (hm:C.matching k 0)
    (hd0:C.P.d=0) (he0:C.P.e=0):False:=by
  have hf1:C.P.f (C.uvec k) 1≠0:=by simp [Params.f,hm.1.1,hd0,ha,hm.1.2 1 (by decide)]
  have hf2:C.P.f (C.uvec k) 2≠0:=by simp [Params.f,hm.1.1,he0,ha,hm.1.2 2 (by decide)]
  have h10:C.Kmat 1 0=0:=by
    by_contra hn
    exact hf1 (missing_primary_incoming C hT ha ha1 k 1 0 (by decide) hm.2.1 (hm.2.2 1 (by decide)) hn)
  have h20:C.Kmat 2 0=0:=by
    by_contra hn
    exact hf2 (missing_primary_incoming C hT ha ha1 k 2 0 (by decide) hm.2.1 (hm.2.2 2 (by decide)) hn)
  have h1:=C.primary_incoming_one hT ha ha1 j (hd.2 1)
  have h2:=C.primary_incoming_two hT ha ha1 j (hd.2 2)
  rw [h10,hd0,zero_mul,zero_div,sub_zero,mul_zero] at h1
  rw [h20,he0,zero_mul,zero_div,sub_zero,mul_zero] at h2
  obtain ⟨hf1',hf2'⟩:=dense_primary_units C hT ha ha1 j hd
  have ha':C.Kmat 1 1= -1:=by
    have hh:1+C.Kmat 1 1=0:=(mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (hd.2 0))).resolve_right hf1'
    linear_combination hh
  have hb':C.Kmat 2 2=1:=by
    have hh:1-C.Kmat 2 2=0:=(mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (hd.2 0))).resolve_right hf2'
    linear_combination -hh
  exact dense_neutral_primary C hT ha ha1 j hd hd0 he0 ha' hb'
    (matching0_primary_neutral_product C hT ha ha1 k hm hd0 he0 ha' hb')

theorem matching0_no_mirror_shears_forbidden (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k:Fin 9) (hd:C.dense j) (hm:C.matching k 0)
    (hb0:C.P.b=0) (hc0:C.P.c=0):False:=by
  have hg1:C.P.g (C.vvec k) 1≠0:=by simp [Params.g,hm.2.1,hb0,ha,hm.2.2 1 (by decide)]
  have hg2:C.P.g (C.vvec k) 2≠0:=by simp [Params.g,hm.2.1,hc0,ha,hm.2.2 2 (by decide)]
  have h10:C.Kmirror 1 0=0:=by
    by_contra hn
    exact hg1 (missing_mirror_incoming C hT ha ha1 k 1 0 (by decide) hm.1.1 (hm.1.2 1 (by decide)) hn)
  have h20:C.Kmirror 2 0=0:=by
    by_contra hn
    exact hg2 (missing_mirror_incoming C hT ha ha1 k 2 0 (by decide) hm.1.1 (hm.1.2 2 (by decide)) hn)
  have h1:=C.mirror_incoming_one hT ha ha1 j (hd.1 1)
  have h2:=C.mirror_incoming_two hT ha ha1 j (hd.1 2)
  rw [h10,hb0,zero_mul,zero_div,sub_zero,mul_zero] at h1
  rw [h20,hc0,zero_mul,zero_div,sub_zero,mul_zero] at h2
  obtain ⟨hg1',hg2'⟩:=dense_mirror_units C hT ha ha1 j hd
  have hγ:C.Kmirror 1 1=1:=by
    have hh:1-C.Kmirror 1 1=0:=(mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (hd.1 0))).resolve_right hg1'
    linear_combination -hh
  have hη:C.Kmirror 2 2= -1:=by
    have hh:1+C.Kmirror 2 2=0:=(mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (hd.1 0))).resolve_right hg2'
    linear_combination hh
  exact dense_neutral_mirror C hT ha ha1 j hd hb0 hc0 hγ hη
    (matching0_mirror_neutral_product C hT ha ha1 k hm hb0 hc0 hγ hη)

theorem double_matching_exception_forbidden (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k:Fin 9) (hd:C.dense j)
    (hm:(C.Mset 0).card=2) (h:Fin 3) (he:C.uException k h∨C.vException k h):False:=by
  obtain ⟨l,hl⟩:=Finset.card_pos.mp (show 0<(C.Mset 0).card from by omega)
  have hl':C.matching l 0:=(Finset.mem_filter.mp hl).2
  obtain ⟨hP,hQ⟩:=matching_double_column C hT ha ha1 0 hm
  rcases he with he|he
  · have hh:=uException_index C hT ha ha1 k h he
    rcases hh with ⟨rfl,he0⟩|⟨rfl,hd0⟩
    · have h1:=(Uexception1_scalar C hT ha ha1 k he).2.1
      rw [hP 1 (by decide),mul_zero] at h1
      have ha':C.Kmat 1 1= -1:=by
        have h0:1+C.Kmat 1 1=0:=(mul_eq_zero.mp h1).resolve_right (he.1.2 0)
        linear_combination h0
      have hinc:=C.primary_incoming_one hT ha ha1 j (hd.2 1)
      rw [ha',hP 1 (by decide)] at hinc
      simp only [add_neg_cancel,zero_mul,zero_sub,mul_zero] at hinc
      have hzero:-(C.P.d*C.uvec j 2/C.P.a)=0:=(mul_eq_zero.mp hinc).resolve_right (hd.2 0)
      have hd':C.P.d=0:= (mul_eq_zero.mp ((div_eq_zero_iff.mp (neg_eq_zero.mp hzero)).resolve_right ha)).resolve_right (hd.1 2)
      exact matching0_no_primary_shears_forbidden C hT ha ha1 j l hd hl' hd' he0
    · have h1:=(Uexception2_scalar C hT ha ha1 k he).2.1
      rw [hP 2 (by decide),mul_zero] at h1
      have hb':C.Kmat 2 2=1:=by
        have h0:1-C.Kmat 2 2=0:=(mul_eq_zero.mp h1).resolve_right (he.1.2 0)
        linear_combination -h0
      have hinc:=C.primary_incoming_two hT ha ha1 j (hd.2 2)
      rw [hb',hP 2 (by decide)] at hinc
      simp only [sub_self,zero_mul,zero_sub,mul_zero] at hinc
      have hzero:-(C.P.e*C.uvec j 1/C.P.a)=0:=(mul_eq_zero.mp hinc).resolve_right (hd.2 0)
      have he':C.P.e=0:= (mul_eq_zero.mp ((div_eq_zero_iff.mp (neg_eq_zero.mp hzero)).resolve_right ha)).resolve_right (hd.1 1)
      exact matching0_no_primary_shears_forbidden C hT ha ha1 j l hd hl' hd0 he'
  · have hh:=vException_index C hT ha ha1 k h he
    rcases hh with ⟨rfl,hc0⟩|⟨rfl,hb0⟩
    · have h1:=(Vexception1_scalar C hT ha ha1 k he).2.1
      rw [hQ 1 (by decide),mul_zero] at h1
      have hg':C.Kmirror 1 1=1:=by
        have h0:1-C.Kmirror 1 1=0:=(mul_eq_zero.mp h1).resolve_right (he.1.1 0)
        linear_combination -h0
      have hinc:=C.mirror_incoming_one hT ha ha1 j (hd.1 1)
      rw [hg',hQ 1 (by decide)] at hinc
      simp only [sub_self,zero_mul,zero_sub,mul_zero] at hinc
      have hzero:-(C.P.b*C.vvec j 2/C.P.a)=0:=(mul_eq_zero.mp hinc).resolve_right (hd.1 0)
      have hb':C.P.b=0:= (mul_eq_zero.mp ((div_eq_zero_iff.mp (neg_eq_zero.mp hzero)).resolve_right ha)).resolve_right (hd.2 2)
      exact matching0_no_mirror_shears_forbidden C hT ha ha1 j l hd hl' hb' hc0
    · have h1:=(Vexception2_scalar C hT ha ha1 k he).2.1
      rw [hQ 2 (by decide),mul_zero] at h1
      have hh':C.Kmirror 2 2= -1:=by
        have h0:1+C.Kmirror 2 2=0:=(mul_eq_zero.mp h1).resolve_right (he.1.1 0)
        linear_combination h0
      have hinc:=C.mirror_incoming_two hT ha ha1 j (hd.1 2)
      rw [hh',hQ 2 (by decide)] at hinc
      simp only [add_neg_cancel,zero_mul,zero_sub,mul_zero] at hinc
      have hzero:-(C.P.c*C.vvec j 1/C.P.a)=0:=(mul_eq_zero.mp hinc).resolve_right (hd.1 0)
      have hc':C.P.c=0:= (mul_eq_zero.mp ((div_eq_zero_iff.mp (neg_eq_zero.mp hzero)).resolve_right ha)).resolve_right (hd.2 1)
      exact matching0_no_mirror_shears_forbidden C hT ha ha1 j l hd hl' hb0 hc'

#print axioms matching0_no_primary_shears_forbidden
#print axioms matching0_no_mirror_shears_forbidden
#print axioms double_matching_exception_forbidden
end M3Weighted233

/-! Canonical source body: Weighted233Curve -/

/-! Quadratic vector curves used in the exceptional terminal. Their
dyad span has at most five dimensions, including the leading dyad.
The four dense products, exceptional evaluation and matching
leading product are thus subject to a genuine linear dependence. -/
namespace M3Weighted233
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def evalQuad (U:Fin 3→Vec3 K) (t:K):Vec3 K:=U 0+t • U 1+t^2 • U 2

def curveCoeffs (U V:Fin 3→Vec3 K):Fin 5→Mat3 K:=
 ![dyad (U 0) (V 0),
   dyad (U 0) (V 1)+dyad (U 1) (V 0),
   dyad (U 0) (V 2)+dyad (U 1) (V 1)+dyad (U 2) (V 0),
   dyad (U 1) (V 2)+dyad (U 2) (V 1),
   dyad (U 2) (V 2)]

def curveSpan (U V:Fin 3→Vec3 K):Submodule K (Mat3 K):=
  Submodule.span K (Set.range (curveCoeffs U V))

theorem curve_eval_coeffs (U V:Fin 3→Vec3 K) (t:K):
    dyad (evalQuad U t) (evalQuad V t)=
      ∑ i:Fin 5,t^i.val • curveCoeffs U V i:=by
  ext i j
  simp [evalQuad,curveCoeffs,dyad,Matrix.vecMulVec_apply,Matrix.sum_apply,Matrix.add_apply,
    Matrix.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

theorem curve_mem (U V:Fin 3→Vec3 K) (t:K):
    dyad (evalQuad U t) (evalQuad V t)∈curveSpan U V:=by
  rw [curve_eval_coeffs]
  exact Submodule.sum_mem _ (fun i hi=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))

theorem curve_lead_mem (U V:Fin 3→Vec3 K):dyad (U 2) (V 2)∈curveSpan U V:=
  Submodule.subset_span ⟨4,rfl⟩

theorem curve_dim (U V:Fin 3→Vec3 K):Module.finrank K (curveSpan U V)≤5:=by
  classical
  unfold curveSpan
  have he:=finrank_span_le_card (R:=K) (Set.range (curveCoeffs U V))
  have hc:=Fintype.card_range_le (curveCoeffs U V)
  rw [Set.toFinset_card] at he
  exact he.trans (hc.trans (by decide))

theorem curve_affine_dim (U V:Fin 3→Vec3 K) (hU:U 2=0) (hV:V 2=0):
    Module.finrank K (curveSpan U V)≤3:=by
  classical
  let c:Fin 3→Mat3 K:=![curveCoeffs U V 0,curveCoeffs U V 1,curveCoeffs U V 2]
  have hle:curveSpan U V≤Submodule.span K (Set.range c):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0,rfl⟩
    · exact Submodule.subset_span ⟨1,rfl⟩
    · exact Submodule.subset_span ⟨2,rfl⟩
    · simp [curveCoeffs,hU,hV,dyad,Matrix.vecMulVec_zero,Matrix.zero_vecMulVec]
    · simp [curveCoeffs,hU,hV,dyad,Matrix.vecMulVec_zero,Matrix.zero_vecMulVec]
  have he:=finrank_span_le_card (R:=K) (Set.range c)
  have hc:=Fintype.card_range_le c
  rw [Set.toFinset_card] at he
  exact (Submodule.finrank_mono hle).trans (he.trans (hc.trans (by decide)))

theorem independent_curve_card_le (U V:Fin 3→Vec3 K) {J:Type*} [Fintype J]
    (D:J→Mat3 K) (hli:LinearIndependent K D) (hm:∀j,D j∈curveSpan U V):
    Fintype.card J≤Module.finrank K (curveSpan U V):=by
  have he:Submodule.span K (Set.range D)≤curveSpan U V:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hm j
  rw [←finrank_span_eq_card hli]
  exact Submodule.finrank_mono he

theorem affine_curve_no_four (U V:Fin 3→Vec3 K) (hU:U 2=0) (hV:V 2=0)
    (D:Fin 4→Mat3 K) (hli:LinearIndependent K D) (hm:∀j,D j∈curveSpan U V):
    False:=by
  have he:=independent_curve_card_le U V D hli hm
  have hh:=curve_affine_dim U V hU hV
  simp only [Fintype.card_fin] at he
  omega

theorem quadratic_curve_no_six (U V:Fin 3→Vec3 K)
    (D:Fin 6→Mat3 K) (hli:LinearIndependent K D) (hm:∀j,D j∈curveSpan U V):
    False:=by
  have he:=independent_curve_card_le U V D hli hm
  have hh:=curve_dim U V
  simp only [Fintype.card_fin] at he
  omega

def firstCurveU (a d L0 L1:K):Fin 3→Vec3 K:=
  ![![L0,a*L0,0],![L1,a*L1-d*L0+a,L0],![0,-d*L1,L1]]
def firstCurveV (k s0 s1:K):Fin 3→Vec3 K:=
  ![![k,k*s0,0],![k,k*(s0+s1),s0],![0,k*s1,s1]]
def secondCurveU (e L0 L1:K):Fin 3→Vec3 K:=
  ![![L0,0,-L0],![L1,L0,-L1-e*L0+1],![0,L1,-e*L1]]
def secondCurveV (a k s0 s1:K):Fin 3→Vec3 K:=
  ![![k*a,0,k*a*s0],![-k,s0,k*(a*s1-s0)],![0,s1,-k*s1]]

theorem firstCurveU_eval (a d L0 L1 t:K):
    evalQuad (firstCurveU a d L0 L1) t=
      ![L0+L1*t,(a-d*t)*(L0+L1*t)+a*t,t*(L0+L1*t)]:=by
  funext i;fin_cases i <;> simp [evalQuad,firstCurveU,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem firstCurveV_eval (k s0 s1 t:K):
    evalQuad (firstCurveV k s0 s1) t=
      ![k*(1+t),k*(1+t)*(s0+s1*t),t*(s0+s1*t)]:=by
  funext i;fin_cases i <;> simp [evalQuad,firstCurveV,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem secondCurveU_eval (e L0 L1 t:K):
    evalQuad (secondCurveU e L0 L1) t=
      ![L0+L1*t,t*(L0+L1*t),(-1-e*t)*(L0+L1*t)+t]:=by
  funext i;fin_cases i <;> simp [evalQuad,secondCurveU,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem secondCurveV_eval (a k s0 s1 t:K):
    evalQuad (secondCurveV a k s0 s1) t=
      ![k*(a-t),t*(s0+s1*t),k*(a-t)*(s0+s1*t)]:=by
  funext i;fin_cases i <;> simp [evalQuad,secondCurveV,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

#print axioms curve_eval_coeffs
#print axioms curve_mem
#print axioms curve_lead_mem
#print axioms curve_dim
#print axioms curve_affine_dim
#print axioms affine_curve_no_four
#print axioms quadratic_curve_no_six
#print axioms firstCurveU_eval
#print axioms firstCurveV_eval
#print axioms secondCurveU_eval
#print axioms secondCurveV_eval
end M3Weighted233

/-! Canonical source body: Weighted233NormalizedDense -/

/-! Homogeneous selector equations in the chart u0=v0=1. All
normalizations are local to the already dense selectors; the
physical Brent tape is not rescaled here. -/
namespace M3Weighted233
open M3Foundation
variable {K:Type*} [Field K] [IsAlgClosed K]

def Chart.unorm (C:Chart K) (j:Fin 9):Vec3 K:=fun i=>C.uvec j i/C.uvec j 0
def Chart.vnorm (C:Chart K) (j:Fin 9):Vec3 K:=fun i=>C.vvec j i/C.vvec j 0

theorem Chart.unorm_zero (C:Chart K) (j:Fin 9) (hd:C.dense j):C.unorm j 0=1:=div_self (hd.1 0)
theorem Chart.vnorm_zero (C:Chart K) (j:Fin 9) (hd:C.dense j):C.vnorm j 0=1:=div_self (hd.2 0)
theorem Chart.unorm_nz (C:Chart K) (j:Fin 9) (hd:C.dense j) (i:Fin 3):C.unorm j i≠0:=div_ne_zero (hd.1 i) (hd.1 0)
theorem Chart.vnorm_nz (C:Chart K) (j:Fin 9) (hd:C.dense j) (i:Fin 3):C.vnorm j i≠0:=div_ne_zero (hd.2 i) (hd.2 0)

theorem normalized_f (C:Chart K) (j:Fin 9) (i:Fin 3):
    C.P.f (C.unorm j) i=C.P.f (C.uvec j) i/C.uvec j 0:=by
  fin_cases i <;>simp [Chart.unorm,Params.f,div_eq_mul_inv] <;>ring
theorem normalized_g (C:Chart K) (j:Fin 9) (i:Fin 3):
    C.P.g (C.vnorm j) i=C.P.g (C.vvec j) i/C.vvec j 0:=by
  fin_cases i <;>simp [Chart.vnorm,Params.g,div_eq_mul_inv] <;>ring

theorem normalize_vector_back (u:Vec3 K) (hu:u 0≠0):
    u 0 • (fun i=>u i/u 0)=u:=by
  funext i
  simp [smul_eq_mul] <;>field_simp [hu]

theorem normalized_product_back (C:Chart K) (j:Fin 9) (hd:C.dense j):
    (C.uvec j 0*C.vvec j 0) • dyad (C.unorm j) (C.vnorm j)=C.product j:=by
  ext i l
  simp [Chart.unorm,Chart.vnorm,Chart.product,dyad,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul] <;>field_simp [hd.1 0,hd.2 0]

theorem normalized_products_injective (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k:Fin 9) (hj:C.dense j) (hk:C.dense k)
    (hu:C.unorm j=C.unorm k) (hv:C.vnorm j=C.vnorm k):j=k:=by
  by_contra hne
  have hli:=products_independent C hT ha ha1
  let c:=C.uvec j 0*C.vvec j 0
  let d:=C.uvec k 0*C.vvec k 0
  have hc:c≠0:=mul_ne_zero (hj.1 0) (hj.2 0)
  have hd:d≠0:=mul_ne_zero (hk.1 0) (hk.2 0)
  have he:d • C.product j=c • C.product k:=by
    rw [←normalized_product_back C j hj,←normalized_product_back C k hk,hu,hv,smul_smul,smul_smul]
    change (d*c) • _=(c*d) • _
    rw [mul_comm d c]
  let g:Fin 9→K:=fun i=>(if i=j then d else 0)-(if i=k then c else 0)
  have hlin:∑ i:Fin 9,g i • C.product i=0:=by
    simp [g,sub_smul,Finset.sum_sub_distrib,ite_smul,he]
  have hz:=(Fintype.linearIndependent_iff.mp hli) g hlin j
  simp [g,hne,hd] at hz

theorem Chart.n_primary_incoming_one (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j):
    (1+C.Kmat 1 1)*C.P.f (C.unorm j) 1-C.P.d*C.unorm j 2/C.P.a=
      C.P.f (C.unorm j) 1*C.vnorm j 1*C.Kmat 1 0:=by
  have hh:=C.primary_incoming_one hT ha ha1 j (hd.2 1)
  rw [normalized_f]
  unfold Chart.unorm Chart.vnorm
  field_simp [hd.1 0,hd.2 0,ha] at hh ⊢
  linear_combination hh

theorem Chart.n_primary_incoming_two (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j):
    (1-C.Kmat 2 2)*C.P.f (C.unorm j) 2-C.P.e*C.unorm j 1/C.P.a=
      -C.P.f (C.unorm j) 2*C.vnorm j 2*C.Kmat 2 0:=by
  have hh:=C.primary_incoming_two hT ha ha1 j (hd.2 2)
  rw [normalized_f]
  unfold Chart.unorm Chart.vnorm
  field_simp [hd.1 0,hd.2 0,ha] at hh ⊢
  linear_combination hh

theorem Chart.n_primary_cross_one (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j):
    C.P.f (C.unorm j) 1*(C.Kmat 1 1*C.vnorm j 2-C.Kmat 1 2*C.vnorm j 1)=C.vnorm j 2:=by
  have hh:=C.primary_cross_one hT ha ha1 j (hd.2 1)
  rw [normalized_f]
  unfold Chart.vnorm
  field_simp [hd.1 0,hd.2 0] at hh ⊢
  linear_combination hh

theorem Chart.n_primary_cross_two (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j):
    C.P.f (C.unorm j) 2*(C.Kmat 2 2*C.vnorm j 1-C.Kmat 2 1*C.vnorm j 2)=C.vnorm j 1/C.P.a:=by
  have hh:=C.primary_cross_two hT ha ha1 j (hd.2 2)
  rw [normalized_f]
  unfold Chart.vnorm
  field_simp [hd.1 0,hd.2 0,ha] at hh ⊢
  linear_combination hh

theorem Chart.n_mirror_incoming_one (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j):
    (1-C.Kmirror 1 1)*C.P.g (C.vnorm j) 1-C.P.b*C.vnorm j 2/C.P.a=
      -C.P.g (C.vnorm j) 1*C.unorm j 1*C.Kmirror 1 0:=by
  have hh:=C.mirror_incoming_one hT ha ha1 j (hd.1 1)
  rw [normalized_g]
  unfold Chart.unorm Chart.vnorm
  field_simp [hd.1 0,hd.2 0,ha] at hh ⊢
  linear_combination hh

theorem Chart.n_mirror_incoming_two (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j):
    (1+C.Kmirror 2 2)*C.P.g (C.vnorm j) 2-C.P.c*C.vnorm j 1/C.P.a=
      C.P.g (C.vnorm j) 2*C.unorm j 2*C.Kmirror 2 0:=by
  have hh:=C.mirror_incoming_two hT ha ha1 j (hd.1 2)
  rw [normalized_g]
  unfold Chart.unorm Chart.vnorm
  field_simp [hd.1 0,hd.2 0,ha] at hh ⊢
  linear_combination hh

theorem Chart.n_mirror_cross_one (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j):
    C.P.g (C.vnorm j) 1*(C.Kmirror 1 2*C.unorm j 1-C.Kmirror 1 1*C.unorm j 2)=C.unorm j 2/C.P.a:=by
  have hh:=C.mirror_cross_one hT ha ha1 j (hd.1 1)
  rw [normalized_g]
  unfold Chart.unorm
  field_simp [hd.1 0,hd.2 0,ha] at hh ⊢
  linear_combination hh

theorem Chart.n_mirror_cross_two (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j):
    C.P.g (C.vnorm j) 2*(C.Kmirror 2 1*C.unorm j 2-C.Kmirror 2 2*C.unorm j 1)=C.unorm j 1:=by
  have hh:=C.mirror_cross_two hT ha ha1 j (hd.1 2)
  rw [normalized_g]
  unfold Chart.unorm
  field_simp [hd.1 0,hd.2 0] at hh ⊢
  linear_combination hh

#print axioms normalized_product_back
#print axioms normalized_products_injective
#print axioms Chart.n_primary_incoming_one
#print axioms Chart.n_primary_incoming_two
#print axioms Chart.n_primary_cross_one
#print axioms Chart.n_primary_cross_two
#print axioms Chart.n_mirror_incoming_one
#print axioms Chart.n_mirror_incoming_two
#print axioms Chart.n_mirror_cross_one
#print axioms Chart.n_mirror_cross_two
end M3Weighted233

/-! Canonical source body: Weighted233CurveAlgebra -/
/-! All-characteristic scalar algebra of the two remaining four-dense
curve branches. Denominator guards are explicit; the linear
polynomial L is not assumed to be nonconstant here. -/
namespace M3Weighted233
variable {K:Type*} [Field K]

theorem first_curve_scalar (a d α k l c t r s w f:K)
    (ha:a≠0) (hk:k≠0) (hc:c≠0) (ht:t≠0) (hs:s≠0) (hw:w≠0)
    (hf:f=(r-a+d*t)/a)
    (h2:t*s=k*(1+t)*w)
    (h1:f*(α*w-l*s)=w)
    (hin:(1+α)*f-d*t/a=f*s*c):
    let L0:= -l*k
    let L1:=α-l*k
    let S0:=(1+α-d*L0/a)/c
    let S1:=-d*L1/a/c
    (L0+L1*t≠0)∧(1+t≠0)∧
      r*(L0+L1*t)=(a-d*t)*(L0+L1*t)+a*t∧
      s=S0+S1*t∧
      w*k*(1+t)=t*s:=by
  dsimp only
  let L:= -l*k+(α-l*k)*t
  have hn:1+t≠0:=by
    intro hz;rw [hz,mul_zero,zero_mul] at h2;exact mul_ne_zero ht hs h2
  have hL:f*L=t:=by
    apply mul_right_cancel₀ hs
    dsimp [L]
    linear_combination k*(1+t)*h1+(f*α-1)*h2
  have hL0:L≠0:=by intro hz;rw [hz,mul_zero] at hL;exact ht hL.symm
  have hfn:f≠0:=by intro hz;rw [hz,zero_mul] at hL;exact ht hL.symm
  have hr:r*L=(a-d*t)*L+a*t:=by
    have hh:a*f=r-a+d*t:=by rw [hf];field_simp [ha]
    linear_combination -L*hh+a*hL
  have hS:s=((1+α)-d*L/a)/c:=by
    apply mul_right_cancel₀ hc
    rw [div_mul_cancel₀ _ hc]
    apply mul_left_cancel₀ hfn
    rw [←hL] at hin
    simp only [div_eq_mul_inv] at hin ⊢
    linear_combination -hin
  refine ⟨hL0,hn,hr,?_,?_⟩
  · rw [hS];dsimp [L] <;>ring
  · linear_combination -h2

theorem second_curve_scalar (a e β k l c t r s w f:K)
    (ha:a≠0) (hk:k≠0) (hc:c≠0) (ht:t≠0) (hs:s≠0) (hw:w≠0)
    (hf:f=(1+e*t+r)/a)
    (h1:t*s=k*(a-t)*w)
    (h2:f*(β*w-l*s)=w/a)
    (hin:(1-β)*f-e*t/a= -f*s*c):
    let L0:= -l*k*a
    let L1:=β+l*k
    let S0:=(β-1+e*L0)/c
    let S1:=e*L1/c
    (L0+L1*t≠0)∧(a-t≠0)∧
      r*(L0+L1*t)=(-1-e*t)*(L0+L1*t)+t∧
      s=S0+S1*t∧
      w*k*(a-t)=t*s:=by
  dsimp only
  let L:= -l*k*a+(β+l*k)*t
  have hn:a-t≠0:=by
    intro hz;rw [hz,mul_zero,zero_mul] at h1;exact mul_ne_zero ht hs h1
  have hL:f*L=t/a:=by
    apply mul_right_cancel₀ hs
    dsimp [L]
    rw [div_eq_mul_inv] at h2 ⊢
    linear_combination k*(a-t)*h2+(f*β-a⁻¹)*h1
  have hL0:L≠0:=by intro hz;rw [hz,mul_zero] at hL;exact div_ne_zero ht ha hL.symm
  have hfn:f≠0:=by intro hz;rw [hz,zero_mul] at hL;exact div_ne_zero ht ha hL.symm
  have hr:r*L=(-1-e*t)*L+t:=by
    have hh:a*f=1+e*t+r:=by rw [hf];field_simp [ha]
    have hL':a*(f*L)=t:=by rw [hL];field_simp [ha]
    linear_combination -L*hh+hL'
  have hS:s=((β-1)+e*L)/c:=by
    apply mul_right_cancel₀ hc
    rw [div_mul_cancel₀ _ hc]
    apply mul_left_cancel₀ hfn
    rw [mul_div_assoc,←hL] at hin
    linear_combination hin
  refine ⟨hL0,hn,hr,?_,?_⟩
  · rw [hS];dsimp [L] <;>ring
  · linear_combination -h1

theorem dyad_scaled_both (u v:Vec3 K) (c d:K):
    dyad (c • u) (d • v)=(c*d) • dyad u v:=by
  ext i j;simp [dyad,Matrix.vecMulVec_apply] <;>ring

theorem curve_from_projective (U V:Fin 3→Vec3 K) (t:K) (u v:Vec3 K) (c d:K)
    (hc:c≠0) (hd:d≠0) (hU:evalQuad U t=c • u) (hV:evalQuad V t=d • v):
    dyad u v∈curveSpan U V:=by
  have h:=curve_mem U V t
  rw [hU,hV,dyad_scaled_both] at h
  exact (Submodule.smul_mem_iff _ (mul_ne_zero hc hd)).mp h

theorem curve_lead_from_projective (U V:Fin 3→Vec3 K) (u v:Vec3 K) (c d:K)
    (hc:c≠0) (hd:d≠0) (hU:U 2=c • u) (hV:V 2=d • v):
    dyad u v∈curveSpan U V:=by
  have h:=curve_lead_mem U V
  rw [hU,hV,dyad_scaled_both] at h
  exact (Submodule.smul_mem_iff _ (mul_ne_zero hc hd)).mp h

#print axioms first_curve_scalar
#print axioms second_curve_scalar
#print axioms curve_from_projective
#print axioms curve_lead_from_projective
end M3Weighted233
