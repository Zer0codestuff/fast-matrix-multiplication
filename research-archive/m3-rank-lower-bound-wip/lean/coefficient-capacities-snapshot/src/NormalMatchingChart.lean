import NormalTripleMatchingObstruction
import NormalTriplePlaneKernel
/-! One common-column/side-row matching response chart handles both
mixed compression and alternating normal evaluation. The normal basis
and response rows are chosen before the dual complement tests. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

def rowTriplePack : (Fin 3→Fin 3→K)→ₗ[K]RowTriple (Fin 3→K) where
  toFun x:=(x 0,x 1,x 2)
  map_add' x y:=rfl
  map_smul' c x:=rfl

theorem rowTriplePack_injective :Function.Injective (rowTriplePack (K:=K)):=by
  intro x y he
  funext j
  fin_cases j
  · exact congrArg Prod.fst he
  · exact congrArg (fun z:RowTriple (Fin 3→K)=>z.2.1) he
  · exact congrArg (fun z:RowTriple (Fin 3→K)=>z.2.2) he

set_option backward.isDefEq.respectTransparency false in
theorem normal_matching_chart_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N)) (hN:Module.finrank K N=3)
    (hI:Fintype.card I≤15) (hi:Function.Injective T.gammaLin)
    (eta:Fin 3→K) (heta0:eta≠0) (heta:Disjoint N (normalColumnBank eta))
    (r:Fin 2→Fin 3→K) (hr:LinearIndependent K r)
    (hη:∀ j,dotProduct (r j) eta=0)
    (he:Module.finrank K (T.physicalE eta)=7)
    (hnz:∀ w:Fin 3→K,w≠0→∀ B∈normalTests N,
      (∀ i,T.maskLin eta w i*T.beta B i=0)→B=0)
    (B:Module.Basis (Fin 3) K N) (rows:Fin 3→Fin 3→K) (hRows:LinearIndependent K rows)
    (h00:Matrix.vecMul (r 0) (B 0).val=rows 0)
    (h01:Matrix.vecMul (r 0) (B 1).val=0)
    (h02:Matrix.vecMul (r 0) (B 2).val=rows 1)
    (h10:Matrix.vecMul (r 1) (B 0).val=0)
    (h11:Matrix.vecMul (r 1) (B 1).val=rows 0)
    (h12:Matrix.vecMul (r 1) (B 2).val=rows 2):False:=by
  classical
  obtain ⟨cols,hcols⟩:=dual_three_rows rows hRows
  have hr':LinearIndependent K (![r 0,r 1]:Fin 2→Fin 3→K):=by
    convert hr using 1
    funext j;fin_cases j <;>rfl
  obtain ⟨theta0,theta1,hth00,hth01,hth10,hth11⟩:=dual_pair (r 0) (r 1) hr'
  let theta:Fin 2→Fin 3→K:=![theta0,theta1]
  have hdual:∀ j k,dotProduct (r j) (theta k)=if j=k then 1 else 0:=by
    intro j k
    fin_cases j <;>fin_cases k
    · exact (dotProduct_comm _ _).trans hth00
    · exact (dotProduct_comm _ _).trans hth10
    · exact (dotProduct_comm _ _).trans hth01
    · exact (dotProduct_comm _ _).trans hth11
  let a:Fin 3→Fin 3→K:=![cols 0,cols 0,cols 1]
  let s:Fin 3→Fin 3→K:=![r 0,r 1,r 0]
  let D:NormalComplement (J:=Fin 3) N:={
    basis:=B,a:=a,s:=s,
    dual:=by
      intro j k
      rw [← normalEvalLin_trace N (s j) (a j)]
      change dotProduct (Matrix.vecMul (s j) (B k).val) (a j)=_
      fin_cases j <;> fin_cases k <;> simp [s,a,h00,h01,h02,h10,h11,h12,hcols,dotProduct_zero,zero_dotProduct] }
  have hDη:∀ j,dotProduct (D.s j) eta=0:=by intro j;fin_cases j <;>first | exact hη 0 | exact hη 1
  have hcolLI:LinearIndependent K (![cols 1,cols 2]:Fin 2→Fin 3→K):=by
    apply linearIndependent_fin2.mpr
    refine ⟨?_,?_⟩
    · intro heq
      change cols 2=0 at heq
      have hh:=hcols 2 2
      rw [heq,dotProduct_zero,if_pos rfl] at hh
      exact zero_ne_one hh
    · intro c heq
      change c • cols 2=cols 1 at heq
      have hh:=congrArg (dotLin (rows 1)) heq
      change dotProduct (rows 1) (c • cols 2)=dotProduct (rows 1) (cols 1) at hh
      rw [dotProduct_smul,hcols,hcols,if_neg (by decide:(1:Fin 3)≠2),if_pos rfl,smul_zero] at hh
      exact zero_ne_one hh
  let E:=T.physicalE eta
  let G: (normalPhi D theta r E).ker→ₗ[K]RowTriple (Fin 3→K):=
    rowTriplePack.comp ((normalPhiX D theta E).domRestrict (normalPhi D theta r E).ker)
  have hG:Function.Injective G:=rowTriplePack_injective.comp (normalPhiX_ker_injective D theta r E)
  have h1(x:(normalPhi D theta r E).ker):rowCoordinatesEquiv rows cols hcols x.val.1.val=rowFirst (K:=K) (G x):=by
    have hh:=normalPhi_kernel_expr D theta r E x 0
    rw [if_pos rfl,Fin.sum_univ_three] at hh
    change x.val.1.val=Matrix.vecMulVec (normalPhiX D theta E x.val 0) (Matrix.vecMul (r 0) (B 0).val)+
      Matrix.vecMulVec (normalPhiX D theta E x.val 1) (Matrix.vecMul (r 0) (B 1).val)+
      Matrix.vecMulVec (normalPhiX D theta E x.val 2) (Matrix.vecMul (r 0) (B 2).val) at hh
    rw [h00,h01,h02,Matrix.vecMulVec_zero,add_zero] at hh
    rw [hh]
    exact rowCoordinatesEquiv_first rows cols hcols _ _
  have h2(x:(normalPhi D theta r E).ker):rowCoordinatesEquiv rows cols hcols x.val.2.val=rowSecond (K:=K) (G x):=by
    have hh:=normalPhi_kernel_expr D theta r E x 1
    rw [if_neg (by decide:(1:Fin 2)≠0),Fin.sum_univ_three] at hh
    change x.val.2.val=Matrix.vecMulVec (normalPhiX D theta E x.val 0) (Matrix.vecMul (r 1) (B 0).val)+
      Matrix.vecMulVec (normalPhiX D theta E x.val 1) (Matrix.vecMul (r 1) (B 1).val)+
      Matrix.vecMulVec (normalPhiX D theta E x.val 2) (Matrix.vecMul (r 1) (B 2).val) at hh
    rw [h10,h11,h12,Matrix.vecMulVec_zero,zero_add] at hh
    rw [hh]
    exact rowCoordinatesEquiv_second rows cols hcols _ _
  have hCorr:∀ j k (v:Fin 3→K),v=cols 1∨v=cols 2→
      dotProduct (Matrix.vecMul (r k) (D.basis j).val) v=0∨
        D.a j∈Submodule.span K ({cols 1,cols 2}:Set (Fin 3→K)):=by
    intro j k v hv
    fin_cases j
    · left
      fin_cases k
      · change dotProduct (Matrix.vecMul (r 0) (B 0).val) v=0
        rw [h00]
        rcases hv with rfl|rfl <;> simp [hcols]
      · change dotProduct (Matrix.vecMul (r 1) (B 0).val) v=0
        rw [h10,zero_dotProduct]
    · left
      fin_cases k
      · change dotProduct (Matrix.vecMul (r 0) (B 1).val) v=0
        rw [h01,zero_dotProduct]
      · change dotProduct (Matrix.vecMul (r 1) (B 1).val) v=0
        rw [h11]
        rcases hv with rfl|rfl <;> simp [hcols]
    · right
      exact Submodule.subset_span (by simp [D,a])
  exact normal_matching_response_impossible h hN hI hi D eta heta0 heta r theta hr hη hDη hdual he hnz rows cols hcols hcolLI G hG h1 h2 hCorr

#print axioms normal_matching_chart_impossible
end M3Foundation
