import HinvRelationDimension
import BinaryPowerSpan

/-! The restriction to a sextic parametrization has degree-ten image
dimension at most 57 in the non-common-component case. On the other
hand the adjugate products force dimension at least 61. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
open scoped BigOperators
variable {K : Type*} [Field K]

def homogeneousImage {n:Nat} (k:Fin n→Polynomial K) (d:Nat) :
    Submodule K (Polynomial K) :=
  (homogeneousSubmodule (Fin n) K d).map (aeval k).toLinearMap

theorem homogeneousImage_mul_mem {n:Nat} {k:Fin n→Polynomial K}
    {d e:Nat} {a b:Polynomial K}
    (ha:a∈homogeneousImage k d) (hb:b∈homogeneousImage k e) :
    a*b∈homogeneousImage k (d+e) := by
  obtain ⟨p,hp,rfl⟩:=ha
  obtain ⟨q,hq,rfl⟩:=hb
  exact ⟨p*q,(show (p*q).IsHomogeneous (d+e) from MvPolynomial.IsHomogeneous.mul hp hq),map_mul (aeval k) p q⟩

theorem homogeneousImage_one {n:Nat} (k:Fin n→Polynomial K):
    (1:Polynomial K)∈homogeneousImage k 0 :=
  ⟨1,isHomogeneous_one _ _,map_one (aeval k)⟩

theorem homogeneousImage_relation_bound
    (k:Fin 4→Polynomial K) {Q D:MvPolynomial (Fin 4) K}
    (hQ:Prime Q) (hD:D≠0) (hND:¬Q∣D)
    (hQdeg:Q.IsHomogeneous 2) (hDdeg:D.IsHomogeneous 3)
    (hQzero:aeval k Q=0) (hDzero:aeval k D=0) :
    Module.finrank K (homogeneousImage k 10)≤57 := by
  let S:=homogeneousSubmodule (Fin 4) K 10
  let R:=homogeneousMultiple Q 8⊔homogeneousMultiple D 7
  let F:=((aeval k).toLinearMap).domRestrict S
  letI :Module.Finite K S:=homogeneous_finite 4 10
  have hR:R≤S:=sup_le (homogeneousMultiple_le hQdeg rfl) (homogeneousMultiple_le hDdeg rfl)
  have hk: R.comap S.subtype≤LinearMap.ker F:=by
    intro x hx
    apply LinearMap.mem_ker.mpr
    change aeval k x.val=0
    change x.val∈R at hx
    obtain ⟨p,hp,q,hq,hpq⟩:=Submodule.mem_sup.mp hx
    obtain ⟨a,ha,haeq⟩:=hp
    obtain ⟨b,hb,hbeq⟩:=hq
    change Q*a=p at haeq
    change D*b=q at hbeq
    rw [←hpq,←haeq,←hbeq,map_add,map_mul,map_mul,hQzero,hDzero,zero_mul,zero_mul,add_zero]
  have hr:=quadric_cubic_relation_dim hQ hD hND hQdeg hDdeg
  change 229≤Module.finrank K R at hr
  have heq:Module.finrank K (R.comap S.subtype)=Module.finrank K R:=
    (Submodule.comapSubtypeEquivOfLe hR).finrank_eq
  have hrk:=Submodule.finrank_mono hk
  have hdim:=F.finrank_range_add_finrank_ker
  have hS:Module.finrank K S=286:=(homogeneous_4_at_degrees (K:=K)).1
  have hRan:LinearMap.range F=homogeneousImage k 10:=LinearMap.range_domRestrict S _
  rw [hRan,hS] at hdim
  omega

theorem homogeneousImage_plane_relation_bound
    (k:Fin 3→Polynomial K) {D:MvPolynomial (Fin 3) K}
    (hD:D≠0) (hDdeg:D.IsHomogeneous 3) (hzero:aeval k D=0) :
    Module.finrank K (homogeneousImage k 10)≤30 := by
  let S:=homogeneousSubmodule (Fin 3) K 10
  let R:=homogeneousMultiple D 7
  let F:=((aeval k).toLinearMap).domRestrict S
  letI :Module.Finite K S:=homogeneous_finite 3 10
  have hR:R≤S:=homogeneousMultiple_le hDdeg rfl
  have hk:R.comap S.subtype≤LinearMap.ker F:=by
    intro x hx
    change x.val∈R at hx
    apply LinearMap.mem_ker.mpr
    change aeval k x.val=0
    obtain ⟨a,ha,he⟩:=hx
    change D*a=x.val at he
    rw [←he,map_mul,hzero,zero_mul]
  have hr:Module.finrank K R=36:=
    (homogeneousMultiple_dimension hD 7).trans (homogeneous_3_at_degrees (K:=K)).2
  have heq:Module.finrank K (R.comap S.subtype)=Module.finrank K R:=
    (Submodule.comapSubtypeEquivOfLe hR).finrank_eq
  have hrk:=Submodule.finrank_mono hk
  have hdim:=F.finrank_range_add_finrank_ker
  have hS:Module.finrank K S=66:=(homogeneous_3_at_degrees (K:=K)).1
  have hRan:LinearMap.range F=homogeneousImage k 10:=LinearMap.range_domRestrict S _
  rw [hRan,hS] at hdim
  omega

open Polynomial in
theorem homogeneousImage_power_monomial
    {n:Nat} (k:Fin n→K[X]) (L M:K[X])
    (hL:∀ j:Nat,j≤2→L*Polynomial.X^j∈homogeneousImage k 2)
    (hM:∀ j:Nat,j≤2→M*Polynomial.X^j∈homogeneousImage k 2) :
    ∀ m i j:Nat,i≤m→j≤2*m→L^i*M^(m-i)*Polynomial.X^j∈homogeneousImage k (2*m) := by
  intro m
  induction m with
  | zero =>
    intro i j hi hj
    have hi0:i=0:=by omega
    have hj0:j=0:=by omega
    simpa [hi0,hj0] using homogeneousImage_one k
  | succ m IH =>
    intro i j hi hj
    let r:=min 2 j
    have hr:r≤2:=Nat.min_le_left _ _
    have hrj:r≤j:=Nat.min_le_right _ _
    have hj':j-r≤2*m:=by dsimp [r];omega
    have hx:Polynomial.X^j=(Polynomial.X:K[X])^(j-r)*Polynomial.X^r:=by rw [←pow_add,show j-r+r=j by omega]
    by_cases hi0:i=0
    · have hprev:=IH 0 (j-r) (by omega) hj'
      have hprod:=homogeneousImage_mul_mem hprev (hM r hr)
      rw [show 2*(m+1)=2*m+2 by omega]
      have he:L^i*M^(m+1-i)*Polynomial.X^j=(L^0*M^(m-0)*Polynomial.X^(j-r))*(M*Polynomial.X^r):=by
        rw [hi0]
        simp only [Nat.sub_zero,pow_zero,one_mul,pow_succ,hx]
        ring
      rw [he]
      exact hprod
    · have hii:i-1≤m:=by omega
      have hprev:=IH (i-1) (j-r) hii hj'
      have hprod:=homogeneousImage_mul_mem hprev (hL r hr)
      rw [show 2*(m+1)=2*m+2 by omega]
      have hpow:L^i=L^(i-1)*L:=by rw [←pow_succ,show i-1+1=i by omega]
      have he:L^i*M^(m+1-i)*Polynomial.X^j=
          (L^(i-1)*M^(m-(i-1))*Polynomial.X^(j-r))*(L*Polynomial.X^r):=by
        rw [hpow,show m+1-i=m-(i-1) by omega,hx]
        ring
      rw [he]
      exact hprod

open Polynomial in
theorem homogeneousImage_binaryPowerSpan_le
    {n:Nat} (k:Fin n→K[X]) (L M:K[X])
    (hL:∀ j:Nat,j≤2→L*Polynomial.X^j∈homogeneousImage k 2)
    (hM:∀ j:Nat,j≤2→M*Polynomial.X^j∈homogeneousImage k 2) (m:Nat) :
    binaryPowerSpan L M m (2*m)≤homogeneousImage k (2*m) := by
  apply Submodule.span_le.mpr
  rintro p ⟨i,hi,q,hq,rfl⟩
  rw [q.as_sum_support,Finset.mul_sum]
  apply Submodule.sum_mem
  intro j hj
  have hj':j≤2*m:=(Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)).trans hq
  have hmon:=homogeneousImage_power_monomial k L M hL hM m i j hi hj'
  have hsmul:=Submodule.smul_mem (homogeneousImage k (2*m)) (q.coeff j) hmon
  rw [←Polynomial.C_mul_X_pow_eq_monomial]
  rw [Polynomial.smul_eq_C_mul] at hsmul
  convert hsmul using 1
  ring

open Polynomial in
theorem homogeneousImage_adjugate_lower
    {n:Nat} (k:Fin n→K[X]) (L M:K[X])
    (hLd:L.natDegree=10) (hMd:M.natDegree=10) (hLM:IsCoprime L M)
    (hL:∀ j:Nat,j≤2→L*Polynomial.X^j∈homogeneousImage k 2)
    (hM:∀ j:Nat,j≤2→M*Polynomial.X^j∈homogeneousImage k 2) :
    61≤Module.finrank K (homogeneousImage k 10) := by
  have hle:Polynomial.degreeLT K 61≤homogeneousImage k 10:=by
    intro p hp
    have hpd:p.natDegree≤60:=by
      by_cases hp0:p=0
      · simp [hp0]
      · have hp' := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr (Polynomial.mem_degreeLT.mp hp)
        omega
    have hb:=binaryPowerSpan_all L M 10 (by decide) hLd hMd hLM 5 p hpd
    exact homogeneousImage_binaryPowerSpan_le k L M hL hM 5 hb
  letI:=homogeneous_finite (K:=K) n 10
  letI :Module.Finite K (homogeneousImage k 10):=by unfold homogeneousImage;infer_instance
  have hd:=Submodule.finrank_mono hle
  rwa [degreeLT_dimension] at hd

set_option pp.fullNames true
#print axioms homogeneousImage_mul_mem
#print axioms homogeneousImage_relation_bound
#print axioms homogeneousImage_plane_relation_bound
#print axioms homogeneousImage_power_monomial
#print axioms homogeneousImage_binaryPowerSpan_le
#print axioms homogeneousImage_adjugate_lower
end M3Integration
