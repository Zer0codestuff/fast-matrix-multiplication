import HinvCoordinateChart
import HinvGroupCostRigidity

/-! The physical response at the node annihilates its own
normalized literal V factors. The exact normal coordinate
chart identifies the node's response-zero linear combination. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial Module
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

def chartResponseColumn
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→F)
    {r:Fin 7→Fin 3→F} {G:MatThree F} (C:HinvCoordinateChart r G)
    (probe:Fin 2→Fin 3→F) (i:I):Fin 4×Fin 2→F:=
  responseColumn T eta C.N C.B probe i

def chartResponseFrame {r:Fin 7→Fin 3→F} {G:MatThree F}
    (C:HinvCoordinateChart r G) (b:Fin 2→Fin 4×Fin 2→F):
    (Fin 4→F)→ₗ[F]Matrix (Fin 2) (Fin 2) F:=
  (normalPairFrame C.N C.B b).comp C.B.equivFun.symm.toLinearMap

theorem chart_response_at_coordinates
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→F)
    {r:Fin 7→Fin 3→F} {G:MatThree F} (C:HinvCoordinateChart r G)
    (probe:Fin 2→Fin 3→F) (i:I) (y:Fin 4→F):
    responseAtNormal C.N C.B (C.B.equivFun.symm y) (chartResponseColumn T eta C probe i)=
      probeLin probe ((T.V i*(C.M y*G)*T.U i).mulVec eta) := by
  rw [chartResponseColumn,responseAtNormal_apply,C.hPhysical]
  rfl

theorem chart_node_response_zero
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→F)
    {r:Fin 7→Fin 3→F} {G:MatThree F} (C:HinvCoordinateChart r G)
    (probe:Fin 2→Fin 3→F) (A:(Fin 3→F)≃ₗ[F](Fin 3→F))
    (hGauge:∀ x,G.mulVec (A x)=x)
    (i:I) (t sigma:F) (hA:(T.U i).mulVec eta=sigma • A (affineQuad t)):
    responseAtNormal C.N C.B (C.B.equivFun.symm (fun j=>eval ![1,t] (C.k j)))
      (chartResponseColumn T eta C probe i)=0 := by
  rw [chart_response_at_coordinates]
  have hx:(![1,t]:Fin 2→F)≠0:=by intro hz;have he:=congrFun hz 0;simp at he
  have hK:=C.hK ![1,t] hx
  have hV:(fun j=>eval ![1,t] (binaryVeronese j))=affineQuad t:=by
    funext j
    fin_cases j <;> simp [binaryVeronese,affineQuad,map_mul,map_pow]
  let y:Fin 4→F:=fun j=>eval ![1,t] (C.k j)
  change probeLin probe ((T.V i*(C.M y*G)*T.U i).mulVec eta)=0
  rw [←Matrix.mulVec_mulVec,hA,Matrix.mulVec_smul,←Matrix.mulVec_mulVec,
    ←Matrix.mulVec_mulVec,hGauge,←hV,hK.2,Matrix.mulVec_zero,smul_zero,map_zero]

theorem chart_frame_at_normal {r:Fin 7→Fin 3→F} {G:MatThree F}
    (C:HinvCoordinateChart r G) (b:Fin 2→Fin 4×Fin 2→F)
    (y:Fin 4→F) (z:Fin 2→F):
    (chartResponseFrame C b y).mulVec z=
      responseAtNormal C.N C.B (C.B.equivFun.symm y) (∑j:Fin 2,z j • b j) := by
  rw [map_sum]
  funext i
  change (∑j:Fin 2,responseAtNormal C.N C.B (C.B.equivFun.symm y) (b j) i*z j)=_
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem chart_response_det_zero_of_nonzero_group_column
    {r:Fin 7→Fin 3→F} {G:MatThree F} (C:HinvCoordinateChart r G)
    (b:Fin 2→Fin 4×Fin 2→F) (y:Fin 4→F)
    (v:Fin 4×Fin 2→F) (hv:v≠0)
    (hmem:v∈Submodule.span F (Set.range b))
    (hz:responseAtNormal C.N C.B (C.B.equivFun.symm y) v=0):
    (chartResponseFrame C b y).det=0 := by
  let f:(Fin 2→F)→ₗ[F](Fin 4×Fin 2→F) := {
    toFun z:=∑j:Fin 2,z j • b j
    map_add' x y:=by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' c x:=by simp [Pi.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum] }
  have hspan:Submodule.span F (Set.range b)≤f.range:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨Pi.single j 1,?_⟩
    fin_cases j <;> simp [f,Pi.single_apply,ite_smul]
  obtain ⟨z,hz'⟩:=hspan hmem
  have hz0:z≠0:=by intro he;apply hv;rw [←hz',he,map_zero]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨z,hz0,?_⟩
  rw [chart_frame_at_normal,show (∑j:Fin 2,z j • b j)=f z from rfl,hz',hz]

theorem chart_response_zero_of_full_group
    {r:Fin 7→Fin 3→F} {G:MatThree F} (C:HinvCoordinateChart r G)
    (b:Fin 2→Fin 4×Fin 2→F) (y:Fin 4→F)
    (L:Submodule F (Fin 4×Fin 2→F))
    (hmem:Submodule.span F (Set.range b)≤L)
    (hz:∀v∈L,responseAtNormal C.N C.B (C.B.equivFun.symm y) v=0):
    chartResponseFrame C b y=0 := by
  ext i j
  have hh:=hz (b j) (hmem (Submodule.subset_span ⟨j,rfl⟩))
  exact congrFun hh i

set_option pp.fullNames true
#print axioms chart_response_at_coordinates
#print axioms chart_node_response_zero
#print axioms chart_frame_at_normal
#print axioms chart_response_det_zero_of_nonzero_group_column
#print axioms chart_response_zero_of_full_group
end M3Integration
