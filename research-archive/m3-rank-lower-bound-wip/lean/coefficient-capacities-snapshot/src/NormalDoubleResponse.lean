import NormalResponseBudget
import NormalSymmetry
/-! Response-space kernel for a two-dimensional normal. The two
physical complementary rows are chosen independently first. -/
open scoped BigOperators Matrix
noncomputable section
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J]

def NormalComplement.correctionLinTwo
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=J) N)
    (theta:Fin 3→K) (j:J) :
    Matrix (Fin 3) (Fin 3) K→ₗ[K]Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 3→K) where
  toFun C:=D.correction C theta j
  map_add' C E:=by
    apply LinearMap.ext
    intro X
    change dotProduct (D.s j) theta • (((D.basis j).val*X*(C+E)).mulVec (D.a j))=_
    simp [NormalComplement.correction,Matrix.mul_add,Matrix.add_mulVec,smul_add]
  map_smul' c C:=by
    apply LinearMap.ext
    intro X
    change dotProduct (D.s j) theta • (((D.basis j).val*X*(c • C)).mulVec (D.a j))=_
    rw [Matrix.mul_smul,Matrix.smul_mulVec]
    exact smul_comm _ _ _

def NormalComplement.adjustedTwo
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=J) N)
    (theta:Fin 3→K) :
    Matrix (Fin 3) (Fin 3) K→ₗ[K]Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 3→K) :=
  physicalRankMapLin theta-∑ j,D.correctionLinTwo theta j

theorem NormalComplement.adjustedTwo_apply
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=J) N)
    (theta:Fin 3→K) (C:Matrix (Fin 3) (Fin 3) K) :
    D.adjustedTwo theta C=physicalRankMap C theta-∑ j,D.correction C theta j := by
  simp [NormalComplement.adjustedTwo,NormalComplement.correctionLinTwo]

theorem NormalComplement.correctionTwo_rowproj
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=J) N)
    (theta s:Fin 3→K) (C:Matrix (Fin 3) (Fin 3) K) (j:J) :
    (dotLin s).comp (D.correction C theta j)=
    dotProduct (D.s j) theta • tracePairLin
      (Matrix.vecMulVec (C.mulVec (D.a j)) (Matrix.vecMul s (D.basis j).val)) := by
  apply linearMap_ext_outer
  intro x v
  change dotProduct s (D.correction C theta j (Matrix.vecMulVec x v))=_
  rw [D.correction_outer,dotProduct_smul]
  change _=dotProduct (D.s j) theta*tracePairLin
    (Matrix.vecMulVec (C.mulVec (D.a j)) (Matrix.vecMul s (D.basis j).val)) (Matrix.vecMulVec x v)
  rw [tracePairLin_outer,Matrix.vecMul_vecMulVec,← Matrix.dotProduct_mulVec]
  simp only [dotProduct_smul,smul_dotProduct,smul_eq_mul,Matrix.dotProduct_mulVec] <;> ring

def tracePairMap : Matrix (Fin 3) (Fin 3) K→ₗ[K]Matrix (Fin 3) (Fin 3) K→ₗ[K]K where
  toFun:=tracePairLin
  map_add' C E:=by
    apply LinearMap.ext
    intro X
    simp [tracePairLin,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c C:=by
    apply LinearMap.ext
    intro X
    simp [tracePairLin,Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem tracePairMap_injective : Function.Injective (tracePairMap (K:=K)) :=
  tracePairLin_injective

theorem NormalComplement.projectedTwo
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=Fin 2) N)
    (theta:Fin 2→Fin 3→K)
    (hdual:∀ j k,dotProduct (D.s j) (theta k)=if j=k then 1 else 0)
    (C:Matrix (Fin 3) (Fin 3) K) (j k:Fin 2) :
    (dotLin (D.s j)).comp (D.adjustedTwo (theta k) C)=
      tracePairMap ((if j=k then C else 0)-
        Matrix.vecMulVec (C.mulVec (D.a k)) (Matrix.vecMul (D.s j) (D.basis k).val)) := by
  classical
  have hsum : (∑ l,D.correction C (theta k) l)=D.correction C (theta k) k := by
    apply Finset.sum_eq_single k
    · intro l hl hne
      apply LinearMap.ext
      intro X
      change dotProduct (D.s l) (theta k) • (((D.basis l).val*X*C).mulVec (D.a l))=(0:Fin 3→K)
      rw [hdual,if_neg hne,zero_smul]
    · simp
  rw [D.adjustedTwo_apply,hsum,LinearMap.comp_sub,D.correctionTwo_rowproj,hdual k k,if_pos rfl,one_smul,map_sub]
  congr 1
  apply LinearMap.ext
  intro X
  change dotProduct (D.s j) (tracePairLin C X • theta k)=_
  rw [dotProduct_smul,hdual]
  by_cases he:j=k
  · simp [he,tracePairMap,smul_eq_mul]
  · simp [he,tracePairMap,tracePairLin]

def normalPairCombined
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=J) N)
    (eta:Fin 3→K) (theta:Fin 2→Fin 3→K)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) :
    (Matrix (Fin 3) (Fin 3) K×E×E)→ₗ[K]Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 3→K) where
  toFun x:=physicalRankMapLin eta x.1+D.adjustedTwo (theta 0) x.2.1.val+
    D.adjustedTwo (theta 1) x.2.2.val
  map_add' x y:=by simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add]; abel
  map_smul' c x:=by
    change physicalRankMapLin eta (c • x.1)+D.adjustedTwo (theta 0) (c • x.2.1.val)+
      D.adjustedTwo (theta 1) (c • x.2.2.val)=c • (_+_+_)
    simp only [map_smul,smul_add,RingHom.id_apply]

theorem normal_pair_kernel_equations
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=Fin 2) N)
    (eta:Fin 3→K) (theta:Fin 2→Fin 3→K)
    (hη:∀ j,dotProduct (D.s j) eta=0)
    (hdual:∀ j k,dotProduct (D.s j) (theta k)=if j=k then 1 else 0)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (x:(normalPairCombined D eta theta E).ker) :
    (∀ j:Fin 2, (if j=0 then x.val.2.1.val else x.val.2.2.val)=
      Matrix.vecMulVec (x.val.2.1.val.mulVec (D.a 0)) (Matrix.vecMul (D.s j) (D.basis 0).val)+
      Matrix.vecMulVec (x.val.2.2.val.mulVec (D.a 1)) (Matrix.vecMul (D.s j) (D.basis 1).val)) := by
  intro j
  have he:=congrArg (fun f:Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 3→K)=>(dotLin (D.s j)).comp f)
    (LinearMap.mem_ker.mp x.property)
  change (dotLin (D.s j)).comp
      (physicalRankMap x.val.1 eta+D.adjustedTwo (theta 0) x.val.2.1.val+
        D.adjustedTwo (theta 1) x.val.2.2.val)=_ at he
  have hz : (dotLin (D.s j)).comp (physicalRankMap x.val.1 eta)=0:=by
    apply LinearMap.ext
    intro X
    change dotProduct (D.s j) (tracePairLin x.val.1 X • eta)=0
    rw [dotProduct_smul,hη,smul_zero]
  simp only [LinearMap.comp_add,hz,zero_add,LinearMap.comp_zero,D.projectedTwo theta hdual,← map_add] at he
  have hzero:=tracePairMap_injective (he.trans (map_zero (tracePairMap (K:=K))).symm)
  fin_cases j
  · have hh: x.val.2.1.val-Matrix.vecMulVec (x.val.2.1.val.mulVec (D.a 0)) (Matrix.vecMul (D.s 0) (D.basis 0).val)+
        (0-Matrix.vecMulVec (x.val.2.2.val.mulVec (D.a 1)) (Matrix.vecMul (D.s 0) (D.basis 1).val))=0:=hzero
    apply sub_eq_zero.mp
    convert hh using 1 <;> (abel <;> try exact add_left_comm _ _ _)
  · have hh:(0-Matrix.vecMulVec (x.val.2.1.val.mulVec (D.a 0)) (Matrix.vecMul (D.s 1) (D.basis 0).val))+
        (x.val.2.2.val-Matrix.vecMulVec (x.val.2.2.val.mulVec (D.a 1)) (Matrix.vecMul (D.s 1) (D.basis 1).val))=0:=hzero
    apply sub_eq_zero.mp
    convert hh using 1 <;> (abel <;> try exact add_left_comm _ _ _)

#print axioms NormalComplement.projectedTwo
#print axioms normal_pair_kernel_equations
end M3Foundation
