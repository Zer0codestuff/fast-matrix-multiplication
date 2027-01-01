import RegularCrossRankOpen
import RegularProjectiveLift
/-! The genuine physical f/g projection and the cross-product quotient
of the generic η have the same kernel.  The projected native dyad
rank bound therefore gives the four-column noninjectivity needed for
specialization to arbitrary η. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def crossProbeMatrix (eta theta0 theta1:Fin 3→K) : Matrix (Fin 2) (Fin 3) K:=Matrix.of fun i j=>if i=0 then (eta ⨯₃ theta0) j else (eta ⨯₃ theta1) j

noncomputable def crossProbeRightMap (eta theta0 theta1:Fin 3→K) :
    Matrix (Fin 3) (Fin 2) K→ₗ[K]Matrix (Fin 3) (Fin 3) K where
  toFun M:=M*crossProbeMatrix eta theta0 theta1
  map_add' X Y:=Matrix.add_mul _ _ _
  map_smul' t X:=Matrix.smul_mul _ _ _

theorem RegularResponseRows.cross_projected_vec
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (heta:eta≠0) (v:Fin 3→K) :
    Matrix.vecMul (c.project v) (crossProbeMatrix eta c.theta0 c.theta1)=eta ⨯₃ v := by
  obtain ⟨r,hr⟩:=c.physical_probe_decompose heta v
  conv_rhs=>rw [hr,map_add,map_add,map_smul,map_smul,map_smul,cross_self,smul_zero,zero_add]
  funext j
  simp [crossProbeMatrix,RegularResponseRows.project,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem RegularResponseRows.partial_cross_dyad_at_source
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (heta:eta≠0) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (a kMask k:Fin 3→K) (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB kMask wf).val=Matrix.vecMulVec k c.f)
    (hg:(PartialRep T eta G hB kMask wg).val=Matrix.vecMulVec k c.g) (i:G) :
    crossDyadMap ((T.W i.val).mulVec a) ((T.V i.val).mulVec k) eta=
      T.maskLin eta kMask i.val•crossProbeRightMap eta c.theta0 c.theta1
        (Matrix.vecMulVec ((T.W i.val).mulVec a) (partialWordVector T eta G wf wg i)) := by
  change Matrix.vecMulVec ((T.W i.val).mulVec a) (eta ⨯₃ (T.V i.val).mulVec k)=
    T.maskLin eta kMask i.val•(Matrix.vecMulVec ((T.W i.val).mulVec a) (partialWordVector T eta G wf wg i)*crossProbeMatrix eta c.theta0 c.theta1)
  rw [←c.cross_projected_vec heta ((T.V i.val).mulVec k),←c.partial_special_projective_values G hB kMask k wf wg hf hg i,
    Matrix.smul_vecMul,Matrix.vecMulVec_mul]
  ext p q
  simp [Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc]

theorem RegularResponseRows.fixed_cross_no_four
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (heta:eta≠0) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (a kMask k:Fin 3→K) (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB kMask wf).val=Matrix.vecMulVec k c.f)
    (hg:(PartialRep T eta G hB kMask wg).val=Matrix.vecMulVec k c.g)
    (hgen:FixedCrossRankGeneric T eta a k)
    (hL:Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg))≤3) :
    ∀ (f:Fin 4→G) (x:Fin 3→K),¬Function.Injective (fourColumnMap
      (fun i=>crossDyadMap ((T.W (f i).val).mulVec a) ((T.V (f i).val).mulVec k)) x) := by
  intro f x hi
  have hiη:=hgen (fun i=>(f i).val) x hi
  let E:=dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg)
  let F:=crossProbeRightMap eta c.theta0 c.theta1
  have hE:Module.finrank K E≤3:=hL
  have hsub:(fourColumnMap (fun i=>crossDyadMap ((T.W (f i).val).mulVec a) ((T.V (f i).val).mulVec k)) eta).range≤E.map F := by
    rintro _ ⟨v,rfl⟩
    change (∑ i,v i•crossDyadMap ((T.W (f i).val).mulVec a) ((T.V (f i).val).mulVec k) eta)∈E.map F
    apply Submodule.sum_mem
    intro i hi
    rw [c.partial_cross_dyad_at_source heta G hB a kMask k wf wg hf hg (f i)]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ⟨_,Submodule.subset_span ⟨f i,rfl⟩,rfl⟩)
  have hd:=(Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le F E)
  rw [LinearMap.finrank_range_of_inj hiη,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  omega

#print axioms RegularResponseRows.fixed_cross_no_four
end M3Atoms
