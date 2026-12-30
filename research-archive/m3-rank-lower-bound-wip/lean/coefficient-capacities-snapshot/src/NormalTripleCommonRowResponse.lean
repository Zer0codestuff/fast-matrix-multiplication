import NormalTriplePhysical
/-! Sufficient common-row normal-evaluation complement: an entire
second trace bank is available without corrections. Equality forces
all projected literal response matrices into the fixed physical E. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [Fintype I]

def twoTraceBank (eta theta:Fin 3→K) (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) :
    (Matrix (Fin 3) (Fin 3) K×E)→ₗ[K]Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 3→K) where
  toFun x:=physicalRankMap x.1 eta+physicalRankMap x.2.val theta
  map_add' x y:=by
    change physicalRankMapLin eta (x.1+y.1)+physicalRankMapLin theta (x.2.val+y.2.val)=
      (physicalRankMapLin eta x.1+physicalRankMapLin theta x.2.val)+(physicalRankMapLin eta y.1+physicalRankMapLin theta y.2.val)
    simp only [map_add,Prod.fst_add,Prod.snd_add,Submodule.coe_add]
    abel
  map_smul' c x:=by
    change physicalRankMapLin eta (c • x.1)+physicalRankMapLin theta (c • x.2.val)=
      c • (physicalRankMapLin eta x.1+physicalRankMapLin theta x.2.val)
    simp only [map_smul,smul_add]

set_option backward.isDefEq.respectTransparency false in
theorem twoTraceBank_injective (eta theta:Fin 3→K) (heta:eta≠0)
    (s:Fin 3→K) (hs:dotProduct s eta=0) (ht:dotProduct s theta≠0)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) : Function.Injective (twoTraceBank eta theta E) := by
  intro x y he
  have hC: x.2.val=y.2.val:=by
    apply tracePairLin_injective
    apply LinearMap.ext
    intro X
    have hh:=congrArg (dotLin s) (LinearMap.congr_fun he X)
    change dotProduct s (tracePairLin x.1 X • eta+tracePairLin x.2.val X • theta)=
      dotProduct s (tracePairLin y.1 X • eta+tracePairLin y.2.val X • theta) at hh
    simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,hs,mul_zero,zero_add] at hh
    exact mul_right_cancel₀ ht hh
  have hC0:physicalRankMap x.1 eta=physicalRankMap y.1 eta:=by
    change physicalRankMap x.1 eta+physicalRankMap x.2.val theta=
      physicalRankMap y.1 eta+physicalRankMap y.2.val theta at he
    rw [hC] at he
    exact add_right_cancel he
  have hz:physicalRankMap (x.1-y.1) eta=0:=by
    change physicalRankMapLin eta (x.1-y.1)=0
    rw [map_sub]
    exact sub_eq_zero.mpr hC0
  exact Prod.ext (sub_eq_zero.mp (physicalRankMap_zero_of_nonzero_eta eta heta _ hz)) (Subtype.ext hC)

theorem projected_physicalQ_trace
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta v:Fin 3→K) (i:I) :
    (dotLin v).comp (T.physicalQ eta i)=
      tracePairLin (Matrix.vecMulVec ((T.U i).mulVec eta) (Matrix.vecMul v (T.V i))) := by
  apply linearMap_ext_outer
  intro a w
  change dotProduct v (T.physicalQ eta i (Matrix.vecMulVec a w))=_
  rw [MatrixTape.physicalQ_outer,dotProduct_smul,T.maskLin_dot,tracePairLin_outer,Matrix.vecMul_vecMulVec,smul_dotProduct]
  simp only [Matrix.dotProduct_mulVec]

set_option backward.isDefEq.respectTransparency false in
theorem normal_common_row_response
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N)) (hI:Fintype.card I≤15)
    (hi:Function.Injective T.gammaLin) (D:NormalComplement (J:=Fin 3) N)
    (eta theta s t:Fin 3→K) (heta:eta≠0) (hdisj:Disjoint N (normalColumnBank eta))
    (hD:∀ j,D.s j=s) (hs:dotProduct s eta=0) (hsθ:dotProduct s theta=0)
    (ht:dotProduct t eta=0) (htθ:dotProduct t theta≠0)
    (he:6≤Module.finrank K (T.physicalE eta)) :
    Module.finrank K (T.physicalE eta)=6∧
    ∀ i v,dotProduct v eta=0→
      Matrix.vecMulVec ((T.U i).mulVec eta) (Matrix.vecMul v ((T.liftNormal D).V i))∈T.physicalE eta := by
  classical
  let E:=T.physicalE eta
  change 6≤Module.finrank K E at he
  let R:=T.liftNormal D
  let L:=Submodule.span K (Set.range (R.physicalQ eta))
  have hDη(j:Fin 3):dotProduct (D.s j) eta=0:=by rw [hD,hs]
  obtain ⟨hEta,hE⟩:=h.normal_triple_response_space hi D eta heta hdisj hDη
  have hθ(C:Matrix (Fin 3) (Fin 3) K) (hC:C∈E):physicalRankMap C theta∈L:=by
    have hh:=hE C hC theta
    rw [D.adjustedTwo_apply] at hh
    have hz(j:Fin 3):D.correction C theta j=0:=by
      apply LinearMap.ext
      intro X
      change dotProduct (D.s j) theta • (((D.basis j).val*X*C).mulVec (D.a j))=0
      rw [hD,hsθ,zero_smul]
    simpa [hz] using hh
  let F:=twoTraceBank eta theta E
  have hF:F.range≤L:=by
    rintro z ⟨x,rfl⟩
    exact L.add_mem (hEta x.1) (hθ x.2.val x.2.property)
  have hdim:Module.finrank K F.range=9+Module.finrank K E:=by
    rw [← (LinearEquiv.ofInjective F (twoTraceBank_injective eta theta heta t ht htθ E)).finrank_eq]
    simp [Module.finrank_prod,Module.finrank_matrix]
  have hL:Module.finrank K L≤15:=(finrank_range_le_card (R.physicalQ eta)).trans hI
  have hdimLe:=Submodule.finrank_mono hF
  rw [hdim] at hdimLe
  have he6:Module.finrank K E=6:=by omega
  have hEq:F.range=L:=Submodule.eq_of_le_of_finrank_le hF (by rw [hdim,he6]; omega)
  refine ⟨he6,?_⟩
  intro i v hv
  have hQ:R.physicalQ eta i∈L:=Submodule.subset_span ⟨i,rfl⟩
  rw [← hEq] at hQ
  obtain ⟨x,hx⟩:=hQ
  have hh:=congrArg (fun Q:Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 3→K)=>(dotLin v).comp Q) hx
  change (dotLin v).comp (physicalRankMap x.1 eta+physicalRankMap x.2.val theta)=_ at hh
  rw [LinearMap.comp_add,projected_physicalQ_trace] at hh
  have h1:(dotLin v).comp (physicalRankMap x.1 eta)=0:=by
    apply LinearMap.ext; intro X
    change dotProduct v (tracePairLin x.1 X • eta)=0
    rw [dotProduct_smul,hv,smul_zero]
  have h2:(dotLin v).comp (physicalRankMap x.2.val theta)=tracePairMap (dotProduct v theta • x.2.val):=by
    apply LinearMap.ext; intro X
    change dotProduct v (tracePairLin x.2.val X • theta)=tracePairMap (dotProduct v theta • x.2.val) X
    rw [dotProduct_smul,map_smul,LinearMap.smul_apply]
    exact mul_comm _ _
  rw [h1,h2,zero_add] at hh
  have heq:=tracePairMap_injective hh
  change dotProduct v theta • x.2.val=Matrix.vecMulVec ((R.U i).mulVec eta) (Matrix.vecMul v (R.V i)) at heq
  change Matrix.vecMulVec ((R.U i).mulVec eta) (Matrix.vecMul v (R.V i))∈E
  rw [← heq]
  exact E.smul_mem _ x.2.property

#print axioms twoTraceBank_injective
#print axioms projected_physicalQ_trace
#print axioms normal_common_row_response
end M3Foundation
