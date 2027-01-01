import BR09ZeroNativePack
import BMixedImageGuardsPack


/- SOURCE R09MixedNativeModel.lean -/
namespace M3Graph.R09Loc
open M3R09Linear M3MixedLaurent
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K] [M3R09Linear.LinearCertificate]

theorem mixed_literal_models (q r:K) (hq:q≠0) (hr:r≠0)
    (D:LiteralChart (![1,q,r]:Fin 3→K))
    (hU:actualZ D 47=0) (hV:actualZ D 192=0) (hW:actualZ D 202=1-r):
    ∀t:Fin 3,SliceModel (basisResidualBank D t) (basisResidualBank D (t+1)) (basisResidualBank D (t+2)) (mixedSliceAt q r t):=by
  have h:=literalHold_residual 1 q r 0 0 (1-r) one_ne_zero hq hr D hU hV hW
  have h0:∀a b c:Fin 6,evalTensor ![1,q,r,0,0,1-r] canonicalBase a b c=∑i:Fin 9,rawResidualBank D 0 i a*rawResidualBank D 1 i b*rawResidualBank D 2 i c:=by
    intro a b c;exact (congrFun (congrFun (congrFun h a) b) c).symm
  have hRaw (t:Fin 3) (a b c:Fin 6):evalTensor ![1,q,r,0,0,1-r] (rotatedTensor canonicalBase t) a b c=
      ∑i:Fin 9,rawResidualBank D t i a*rawResidualBank D (t+1) i b*rawResidualBank D (t+2) i c:=by
    fin_cases t
    · exact h0 a b c
    · calc
        _=∑i:Fin 9,rawResidualBank D 0 i c*rawResidualBank D 1 i a*rawResidualBank D 2 i b:=by
          simpa [evalTensor,rotatedTensor] using h0 c a b
        _=_:=by
          apply Finset.sum_congr rfl
          intro i hi
          change rawResidualBank D 0 i c*rawResidualBank D 1 i a*rawResidualBank D 2 i b=
            rawResidualBank D 1 i a*rawResidualBank D 2 i b*rawResidualBank D 0 i c
          ring
    · simpa [evalTensor,rotatedTensor,mul_comm,mul_left_comm,mul_assoc] using h0 b c a
  intro t
  have hT (a b c:Fin 6):mixedTransformed (![1,q,r,0,0,1-r]:Fin 6→K) t a b c=
      ∑i:Fin 9,basisResidualBank D t i a*basisResidualBank D (t+1) i b*basisResidualBank D (t+2) i c:=by
    unfold mixedTransformed
    let pp:Fin 3→K:=![1,q,r]
    change basisAction (pp t) a (fun i=>basisAction (pp (t+1)) b
      (fun j=>basisAction (pp (t+2)) c (fun k=>
        evalTensor (![1,q,r,0,0,1-r]:Fin 6→K) (rotatedTensor canonicalBase t) i j k)))=_
    simp_rw [hRaw,basisAction_sum,basisAction_mul_left,basisAction_mul_right]
    apply Finset.sum_congr rfl
    intro i hi
    simp_rw [basisAction_mul_left,basisAction_mul_right] <;>rfl
  constructor
  intro x b c
  rw [←mixedSlice_linear q r t x b c]
  have he (a:Fin 6):mixedSliceAt q r t (e6 a) b c=∑i:Fin 9,basisResidualBank D t i a*basisResidualBank D (t+1) i b*basisResidualBank D (t+2) i c:=
    (mixedTransformed_eq_coeff (![1,q,r,0,0,1-r]:Fin 6→K) t a b c).symm.trans (hT a b c)
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  change (∑a:Fin 6,x a*(basisResidualBank D t i a*basisResidualBank D (t+1) i b*basisResidualBank D (t+2) i c))=
    (∑a:Fin 6,basisResidualBank D t i a*x a)*basisResidualBank D (t+1) i b*basisResidualBank D (t+2) i c
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha;ring

theorem mixedSliceA_SR_ann (q r:K) (x z:Test6 K) (hx:x∈testS) (hz:z∈testR):
    (mixedSliceA q r x).mulVec z=0:=by
  obtain ⟨h3,h4,h5⟩:=(mem_testS x).mp hx
  obtain ⟨h1,h2,h4',h5'⟩:=(mem_testR z).mp hz
  funext i;fin_cases i <;>simp [mixedSliceA,mixedMatrixA,zeroMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,h3,h4,h5,h1,h2,h4',h5']

theorem mixedSliceB_SR_ann (q r:K) (x z:Test6 K) (hx:x∈testS) (hz:z∈testR):
    (mixedSliceB q r x).mulVec z=0:=by
  obtain ⟨h3,h4,h5⟩:=(mem_testS x).mp hx
  obtain ⟨h1,h2,h4',h5'⟩:=(mem_testR z).mp hz
  funext i;fin_cases i <;>simp [mixedSliceB,mixedMatrixB,zeroMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,h3,h4,h5,h1,h2,h4',h5']

theorem SliceModel.restricted_dim {U V W:Bank9 K} {M:Test6 K→ₗ[K]Matrix (Fin 6) (Fin 6) K}
    (h:SliceModel U V W M) (P:Submodule K (Test6 K)) (hn:∀x∈P,(M x).rank≤1→x=0):
    Module.finrank K (testCode U P)=Module.finrank K P:=by
  let F:P→ₗ[K](Fin 9→K):=(testEval U).comp P.subtype
  have hi:Function.Injective F:=by
    intro x y he
    have hzero:testEval U (x.val-y.val)=0:=by
      have hh: testEval U x.val=testEval U y.val:=he
      simp [map_sub,hh]
    have hr:=slice_rank_le_wordSupp U V W M h (x.val-y.val)
    rw [hzero] at hr
    have hz:wordSupp (0:Fin 9→K)=∅:=by ext i;simp [wordSupp]
    rw [hz,Finset.card_empty] at hr
    apply Subtype.ext
    exact sub_eq_zero.mp (hn (x.val-y.val) (P.sub_mem x.property y.property) (hr.trans (by decide)))
  have he:F.range=testCode U P:=by
    change ((testEval U).comp P.subtype).range=P.map (testEval U)
    rw [LinearMap.range_comp,Submodule.range_subtype]
  rw [←he,LinearMap.finrank_range_of_inj hi]
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.mixed_literal_models
#print axioms M3Graph.R09Loc.SliceModel.restricted_dim
