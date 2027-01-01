import FiveProbe627
import PlaneFiveCodeReciprocity730
/-! Exact cyclic/reversal word transfer; no dependence on the 730
particular physical normal or common-label set. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K]

theorem PU_beta_word627 (T:Tape730 (K:=K)) (G:Finset (Fin 21)) (r t b:Vec3 K)
    (horth:dotProduct r b=0):
    (fun i:{j // j∈G}=>T.beta (Matrix.vecMulVec t b) i)∈
      (exteriorBeta T.reverse r G).range:=by
  let B:M3Low223.Mat3 (K:=K):=Matrix.vecMulVec b t
  have he:leftApply (Q:=Fin 3) r B=0:=by
    rw [leftApply_eq_vecMul,Matrix.vecMul_vecMulVec,horth,zero_smul]
  refine ⟨⟨B,LinearMap.mem_ker.mpr he⟩,?_⟩
  funext i
  change T.reverse.rotate.rotate.gamma (Matrix.vecMulVec b t) i=T.beta (Matrix.vecMulVec t b) i
  have hh:=transpose_gamma T.rotate.rotate (Matrix.vecMulVec t b) i.val
  rw [Matrix.transpose_vecMulVec] at hh
  exact hh

theorem PV_alpha_word627 (T:Tape730 (K:=K)) (G:Finset (Fin 21)) (b q p:Vec3 K)
    (horth:dotProduct b q=0):
    (fun i:{j // j∈G}=>T.alpha (Matrix.vecMulVec q p) i)∈
      (exteriorBeta T.rotate.rotate b G).range:=by
  let A:M3Low223.Mat3 (K:=K):=Matrix.vecMulVec q p
  have he:leftApply (Q:=Fin 3) b A=0:=by
    rw [leftApply_eq_vecMul,Matrix.vecMul_vecMulVec,horth,zero_smul]
  exact ⟨⟨A,LinearMap.mem_ker.mpr he⟩,rfl⟩

theorem PU_mask_in_PV627 (T:Tape730 (K:=K)) (G:Finset (Fin 21)) (r b x:Vec3 K)
    (horth:dotProduct b r=0):
    (fun i:{j // j∈G}=>T.reverse.gamma (Matrix.vecMulVec x r) i)∈
      (exteriorBeta T.rotate.rotate b G).range:=by
  have hh:=PV_alpha_word627 T G b r x horth
  have he:(fun i:{j // j∈G}=>T.reverse.gamma (Matrix.vecMulVec x r) i)=
      (fun i:{j // j∈G}=>T.alpha (Matrix.vecMulVec r x) i):=by
    funext i
    have hh:=transpose_gamma T.rotate (Matrix.vecMulVec r x) i.val
    rw [Matrix.transpose_vecMulVec] at hh
    exact hh
  rwa [he]

theorem PV_mask_in_PU627 (T:Tape730 (K:=K)) (G:Finset (Fin 21)) (r b x:Vec3 K)
    (horth:dotProduct r b=0):
    (fun i:{j // j∈G}=>T.rotate.rotate.gamma (Matrix.vecMulVec x b) i)∈
      (exteriorBeta T.reverse r G).range:=
  PU_beta_word627 T G r x b horth

#print axioms PU_beta_word627
#print axioms PV_alpha_word627
#print axioms PU_mask_in_PV627
#print axioms PV_mask_in_PU627
end M3Low627
