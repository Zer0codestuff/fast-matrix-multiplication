import MixedRelationLift627
import ArbitraryPlaneFullA730
/-! Elementary intersection of a full rowbank and a full colbank,
each augmented by the same off-bank mixed dyad. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem rowBank_outer627 (r:Vec3 K) (hr:r≠0) (M:M3Low223.Mat3 (K:=K))
    (hM:M∈rowOnlyBank (K∙r)):
    ∃a:Vec3 K,M=Matrix.vecMulVec a r:=by
  obtain ⟨a,ha⟩:=pointBank_outer_exists r M.transpose (show M.transpose∈pointBank r from hM)
  exact ⟨a,by simpa [Matrix.transpose_vecMulVec] using congrArg Matrix.transpose ha⟩

theorem row_separated_probe627 (p r:Vec3 K) (hp:p≠0) (hr:r∉K∙p):
    ∃q:Vec3 K,dotProduct p q=0∧dotProduct r q≠0:=by
  classical
  obtain ⟨k,hk⟩:=M3Pointcap.exists_nonzero_coord hp
  have hex:∃j,p k*r j-p j*r k≠0:=by
    by_contra! h
    apply hr
    refine Submodule.mem_span_singleton.mpr ⟨r k/p k,?_⟩
    funext j
    change r k/p k*p j=r j
    apply (mul_right_cancel₀ hk)
    field_simp [hk]
    linear_combination -(h j)
  obtain ⟨j,hj⟩:=hex
  let q:Vec3 K:=p k•Pi.single j 1-p j•Pi.single k 1
  refine ⟨q,?_,?_⟩
  · change dotProduct p (p k•Pi.single j 1-p j•Pi.single k 1)=0
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_single,dotProduct_single]
    simp [smul_eq_mul,mul_comm]
  · change dotProduct r (p k•Pi.single j 1-p j•Pi.single k 1)≠0
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_single,dotProduct_single]
    simpa [smul_eq_mul] using hj

theorem pure_augmented_row627 (p r t t0:Vec3 K)
    (hp:p≠0) (hr:r∉K∙p) (ht:t≠0) (ht0:t0≠0) (hsep:t0∉K∙t)
    (M:M3Low223.Mat3 (K:=K))
    (hrow:M∈rowOnlyBank (K∙p)⊔K∙Matrix.vecMulVec t0 r)
    (hcol:M∈pointBank t):M∈rowOnlyBank (K∙p):=by
  classical
  obtain ⟨A,hA,B,hB,hAB⟩:=Submodule.mem_sup.mp hrow
  obtain ⟨a,ha⟩:=rowBank_outer627 p hp A hA
  obtain ⟨b,hb⟩:=pointBank_outer_exists t M hcol
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hB
  have he:Matrix.vecMulVec a p+c•Matrix.vecMulVec t0 r=Matrix.vecMulVec t b:=by
    rw [←ha,hc,←hb,hAB]
  obtain ⟨q,hq,hqr⟩:=row_separated_probe627 p r hp hr
  have hh:=congrArg (fun M:M3Low223.Mat3 (K:=K)=>M.mulVec q) he
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,op_smul_eq_smul,hq,
    zero_smul,zero_add,smul_smul] at hh
  have hc0:c=0:=by
    by_contra hn
    apply hsep
    apply (Submodule.smul_mem_iff _ (mul_ne_zero hn hqr)).mp
    rw [hh]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [hc0,zero_smul] at hc
  rw [←hAB,←hc,add_zero]
  exact hA

#print axioms rowBank_outer627
#print axioms row_separated_probe627
#print axioms pure_augmented_row627
end M3Low627
