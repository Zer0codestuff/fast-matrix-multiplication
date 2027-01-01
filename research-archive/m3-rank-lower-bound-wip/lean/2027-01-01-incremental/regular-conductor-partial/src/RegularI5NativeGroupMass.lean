import RegularI5GroupLift
import RegularI5GroupMomentRanks
/-! Native one-output compression for a pure right group.
The omitted ann(a)-tests vanish, and a single literal B
annihilating the group but not its common column forces the
retained test bank to have rank at most one. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem retained_pure_group_test_mass
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G J:Finset I) (hJG:J⊆G) (a k v:Fin 3→K) (hk:k≠0)
    (B:Matrix (Fin 3) (Fin 3) K) (hB:B.mulVec v≠0)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hDir:∀ i∈J,(T.V i).mulVec k∈K∙v)
    (hBeta:∀ i∈J,T.beta B i=0)
    (hAlpha:∀ r:Fin 3→K,dotProduct r a=0→∀ i∉G,T.alpha (Matrix.vecMulVec v r) i=0):
    Module.finrank K (retainedAlphaSupport T G J)≤1:=by
  classical
  let E:=retainedAlphaSupport T G J
  have hE:E≤pointBank v:=retainedAlphaSupport_pointBank_of_right_line h G J hJG k v hk hV hDir
  have hv:v≠0:=fun hv=>hB (by rw [hv,Matrix.mulVec_zero])
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hv
  let F:=((dotLin a).comp (leftApply (Q:=Fin 3) (unitVec p))).domRestrict E
  have hKer:F.ker=⊥:=by
    apply le_antisymm _ bot_le
    intro A hA
    change A=0
    obtain ⟨r,hr⟩:=pointBank_outer_exists v A.val (hE A.property)
    have hF:=LinearMap.mem_ker.mp hA
    change dotProduct a (leftApply (Q:=Fin 3) (unitVec p) A.val)=0 at hF
    rw [hr,leftApply_eq_vecMul,Matrix.vecMul_vecMulVec,show dotProduct (unitVec p) v=v p by simp [unitVec,single_dotProduct],dotProduct_smul,smul_eq_mul] at hF
    have hRa:dotProduct r a=0:=by
      rw [dotProduct_comm]
      exact (mul_eq_zero.mp hF).resolve_left hp
    have hBA:B*A.val=0:=by
      rw [←h.mul_eq A.val B]
      apply Finset.sum_eq_zero
      intro i hi
      by_cases hg:i∈G
      · by_cases hj:i∈J
        · rw [hBeta i hj,mul_zero,zero_smul]
        · rw [(retainedAlphaSupport_iff T G J hJG A.val).mp A.property i hg hj,zero_mul,zero_smul]
      · rw [hr,hAlpha r hRa i hg,zero_mul,zero_smul]
    rw [hr,Matrix.mul_vecMulVec] at hBA
    have hr0:r=0:=outer_left_injective (B.mulVec v) hB (by simpa using hBA)
    apply Subtype.ext
    rw [hr,hr0,Matrix.vecMulVec_zero] <;> rfl
  have hh:=F.finrank_range_add_finrank_ker
  rw [hKer,finrank_bot] at hh
  have hR:Module.finrank K F.range≤1:=by simpa using Submodule.finrank_le F.range
  change Module.finrank K E≤1
  omega

#print axioms retained_pure_group_test_mass
end M3Atoms
