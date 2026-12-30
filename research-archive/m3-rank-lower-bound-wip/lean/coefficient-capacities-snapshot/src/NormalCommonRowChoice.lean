import NormalTripleCommonRowResponse
import RestrictedGenericPolynomial
import NormalDoubleComplement
/-! If normal row evaluation is invertible somewhere, a nonzero
polynomial open in eta guarantees an invertible response row s in
ann(eta). Rank-one dual complement tests can all use this row. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K:Type*} [Field K] [IsAlgClosed K]

def normalRowEvaluation (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (s:Fin 3→K) :
    N→ₗ[K](Fin 3→K):=(rowApply s).comp N.subtype

noncomputable def normalRowEvalMatrix {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (B:Module.Basis (Fin 3) K N) (s:Fin 3→K):Matrix (Fin 3) (Fin 3) K:=
  fun i j=>Matrix.vecMul s (B j).val i

theorem normalRowEvalMatrix_apply {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (B:Module.Basis (Fin 3) K N) (s:Fin 3→K) (C:N):
    (normalRowEvalMatrix B s).mulVec (B.repr C)=normalRowEvaluation N s C:=by
  have hh:=congrArg (normalRowEvaluation N s) (B.sum_repr C)
  rw [map_sum] at hh
  simp only [map_smul] at hh
  funext i
  have hi:=congrFun hh i
  change (∑ j:Fin 3,B.repr C j*Matrix.vecMul s (B j).val i)=_ at hi
  change (∑ j:Fin 3,Matrix.vecMul s (B j).val i*B.repr C j)=_
  simpa only [mul_comm] using hi

theorem normalRowEvaluation_injective_of_det
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (B:Module.Basis (Fin 3) K N)
    (s:Fin 3→K) (h:(normalRowEvalMatrix B s).det≠0) :Function.Injective (normalRowEvaluation N s):=by
  intro C E he
  apply B.equivFun.injective
  have hI:=Matrix.mulVec_injective_of_det_ne_zero h
  apply hI
  change (normalRowEvalMatrix B s).mulVec (B.repr C)=(normalRowEvalMatrix B s).mulVec (B.repr E)
  rw [normalRowEvalMatrix_apply,normalRowEvalMatrix_apply,he]

theorem normalRowEvalMatrix_det_of_injective
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (B:Module.Basis (Fin 3) K N)
    (s:Fin 3→K) (h:Function.Injective (normalRowEvaluation N s)): (normalRowEvalMatrix B s).det≠0:=by
  have hi:Function.Injective (normalRowEvalMatrix B s).mulVec:=by
    intro x y he
    let C:=B.equivFun.symm x
    let E:=B.equivFun.symm y
    have hx:(B.repr C:Fin 3→K)=x:=B.equivFun.apply_symm_apply x
    have hy:(B.repr E:Fin 3→K)=y:=B.equivFun.apply_symm_apply y
    have hh:normalRowEvaluation N s C=normalRowEvaluation N s E:=by
      rw [← normalRowEvalMatrix_apply B s C,← normalRowEvalMatrix_apply B s E,hx,hy]
      exact he
    exact B.equivFun.symm.injective (h hh)
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hi))

theorem normal_commonrow_complement
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hN:Module.finrank K N=3)
    (s:Fin 3→K) (hs:Function.Injective (normalRowEvaluation N s)) :
    ∃ D:NormalComplement (J:=Fin 3) N,∀ j,D.s j=s:=by
  classical
  have hdim:Module.finrank K N=Module.finrank K (Fin 3→K):=by simp [hN]
  have hsurj:Function.Surjective (normalRowEvaluation N s):=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hs
  have hi:Function.Injective (normalEvalLin N s):=by
    intro a b he
    apply dotLin_injective
    apply LinearMap.ext
    intro r
    obtain ⟨C,hC⟩:=hsurj r
    have hh:=LinearMap.congr_fun he C
    change dotProduct (Matrix.vecMul s C.val) a=dotProduct (Matrix.vecMul s C.val) b at hh
    change Matrix.vecMul s C.val=r at hC
    rw [hC] at hh
    simpa [dotLin,dotProduct_comm] using hh
  have hdim':Module.finrank K (Fin 3→K)=Module.finrank K (Module.Dual K N):=by simp [Subspace.dual_finrank_eq,hN]
  have hsurj':Function.Surjective (normalEvalLin N s):=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').mp hi
  let B:=Module.finBasisOfFinrankEq K N hN
  have ha(j:Fin 3):∃ v:Fin 3→K,normalEvalLin N s v=B.coord j:=hsurj' _
  choose a ha using ha
  let D:NormalComplement (J:=Fin 3) N:={
    basis:=B,a:=a,s:=fun _=>s
    dual:=by
      intro j k
      have hh:=LinearMap.congr_fun (ha j) (B k)
      rw [normalEvalLin_trace] at hh
      simpa [Module.Basis.coord_apply,Finsupp.single_apply,eq_comm] using hh }
  exact ⟨D,fun j=>rfl⟩

noncomputable def responseRowPolynomial (s:Fin 3→K) (q:Fin 3) :Fin 3→MvPolynomial (Fin 3) K:=
  fun j=>MvPolynomial.X q*MvPolynomial.C (s j)-
    (∑ i:Fin 3,MvPolynomial.C (s i)*MvPolynomial.X i)*MvPolynomial.C ((Pi.single q (1:K) : Fin 3→K) j)

def responseRow (s:Fin 3→K) (q:Fin 3) (eta:Fin 3→K) :Fin 3→K:=
  eta q • s-dotProduct s eta • Pi.single q 1

theorem responseRow_ann (s:Fin 3→K) (q:Fin 3) (eta:Fin 3→K) :dotProduct (responseRow s q eta) eta=0:=by
  rw [responseRow,sub_dotProduct,smul_dotProduct,smul_dotProduct,single_dotProduct,one_mul]
  ring

theorem responseRowPolynomial_eval (s:Fin 3→K) (q:Fin 3) (eta:Fin 3→K) (j:Fin 3):
    MvPolynomial.eval eta (responseRowPolynomial s q j)=responseRow s q eta j:=by
  simp [responseRowPolynomial,responseRow,dotProduct,Pi.smul_apply,smul_eq_mul]

noncomputable def normalEvalResponsePolynomial {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (B:Module.Basis (Fin 3) K N) (s:Fin 3→K) (q:Fin 3):MvPolynomial (Fin 3) K:=
  Matrix.det (show Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K) from fun i j=>∑ k:Fin 3,responseRowPolynomial s q k*MvPolynomial.C ((B j).val k i))
/- removed type ascription -/
  --
    -- unused

theorem normalEvalResponsePolynomial_eval {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (B:Module.Basis (Fin 3) K N) (s:Fin 3→K) (q:Fin 3) (eta:Fin 3→K) :
    MvPolynomial.eval eta (normalEvalResponsePolynomial B s q)=(normalRowEvalMatrix B (responseRow s q eta)).det:=by
  unfold normalEvalResponsePolynomial
  rw [RingHom.map_det]
  congr 1
  ext i j
  change MvPolynomial.eval eta (∑ k:Fin 3,responseRowPolynomial s q k*MvPolynomial.C ((B j).val k i))=∑ k:Fin 3,responseRow s q eta k*(B j).val k i
  simp [responseRowPolynomial_eval]

theorem commonrow_response_generic_open
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hN:Module.finrank K N=3)
    (s:Fin 3→K) (hs:Function.Injective (normalRowEvaluation N s)) :
    ∃ p:MvPolynomial (Fin 3) K,p≠0∧∀ eta,MvPolynomial.eval eta p≠0→
      ∃ s':Fin 3→K,dotProduct s' eta=0∧Function.Injective (normalRowEvaluation N s') := by
  classical
  let B:=Module.finBasisOfFinrankEq K N hN
  have hDet:=normalRowEvalMatrix_det_of_injective B s hs
  have hs0:s≠0:=by
    intro hz
    apply hDet
    have he:normalRowEvalMatrix B s=0:=by rw [hz]; ext i j; simp [normalRowEvalMatrix]
    rw [he,Matrix.det_zero]
  obtain ⟨j,hj⟩:=exists_nonzero_coord hs0
  obtain ⟨q,hq⟩:=exists_ne j
  let eta0:Fin 3→K:=Pi.single q 1-(s q/s j) • Pi.single j 1
  have hq1:eta0 q=1:=by simp [eta0,Pi.single_apply,hq,Ne.symm hq]
  have hdot:dotProduct s eta0=0:=by
    rw [show eta0=Pi.single q 1-(s q/s j) • Pi.single j 1 from rfl,dotProduct_sub,dotProduct_smul,dotProduct_single,dotProduct_single,mul_one,mul_one,smul_eq_mul,div_mul_cancel₀ _ hj,sub_self]
  have hResponse:responseRow s q eta0=s:=by rw [responseRow,hq1,hdot,one_smul,zero_smul,sub_zero]
  let p:=normalEvalResponsePolynomial B s q
  have hp:p≠0:=by
    intro hz
    have hh:=normalEvalResponsePolynomial_eval B s q eta0
    change MvPolynomial.eval eta0 p=_ at hh
    rw [hz,map_zero,hResponse] at hh
    exact hDet hh.symm
  refine ⟨p,hp,fun eta he=>⟨responseRow s q eta,responseRow_ann s q eta,?_⟩⟩
  apply normalRowEvaluation_injective_of_det B
  rw [← normalEvalResponsePolynomial_eval]
  exact he

theorem normal_commonrow_response_from_row_eval
    {I:Type*} [Fintype I] {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (h:T.RestrictedExact (normalTests N))
    (hN:Module.finrank K N=3) (hI:Fintype.card I≤15) (hi:Function.Injective T.gammaLin)
    (eta s:Fin 3→K) (heta0:eta≠0) (heta:Disjoint N (normalColumnBank eta))
    (hs:Function.Injective (normalRowEvaluation N s)) (hsη:dotProduct s eta=0)
    (he:6≤Module.finrank K (T.physicalE eta)) :
    ∃ D:NormalComplement (J:=Fin 3) N,(∀ j,D.s j=s)∧
      Module.finrank K (T.physicalE eta)=6∧
      ∀ i v,dotProduct v eta=0→
        Matrix.vecMulVec ((T.U i).mulVec eta) (Matrix.vecMul v ((T.liftNormal D).V i))∈T.physicalE eta := by
  obtain ⟨D,hD⟩:=normal_commonrow_complement N hN s hs
  have hs0:s≠0:=by
    intro hz
    have hdim:Module.finrank K N>0:=by omega
    haveI:Nontrivial N:=Module.nontrivial_of_finrank_pos hdim
    obtain ⟨C,hC⟩:=exists_ne (0:N)
    apply hC
    apply hs
    simp [normalRowEvaluation,hz,rowApply]
  let H:Submodule K (Fin 3→K):=(dotLin s).ker
  have hH:Module.finrank K H=2:=normal_perp_dim_two s hs0
  have hηH:eta∈H:=LinearMap.mem_ker.mpr hsη
  obtain ⟨theta,hth,hli,_⟩:=pair_basis_of_nonzero H hH eta hηH heta0
  obtain ⟨t,t',ht1,ht0,_,_⟩:=dual_pair theta eta hli
  have hh:=normal_common_row_response h hI hi D eta theta s t heta0 heta hD hsη (LinearMap.mem_ker.mp hth) ht0 (by rw [ht1];exact one_ne_zero) he
  exact ⟨D,hD,hh⟩

#print axioms normal_commonrow_complement
#print axioms commonrow_response_generic_open
#print axioms normal_commonrow_response_from_row_eval
end M3Foundation
