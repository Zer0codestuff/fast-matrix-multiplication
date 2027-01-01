import N17UniqueNormal

/-! Physical left-null row equations at an inactive full-U site.
High response rows give fixed two-coordinate covectors, while a low
response row has the same physical left-null covector as its rank-one
right factor. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter Module
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem matrix_rank_two_left_null (V:MatThree K) (hV:V.rank=2) :
    ∃ y:Fin 3→K,y≠0 ∧ Matrix.vecMul y V=0 := by
  have h:=V.transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,Matrix.rank_transpose,hV,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  have hk:V.transpose.mulVecLin.ker≠⊥ := by intro he;rw [he,finrank_bot] at h;omega
  obtain ⟨y,hy,hy0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨y,hy0,?_⟩
  rw [←Matrix.mulVec_transpose]
  exact hy

theorem n17_left_null_response
    {L:Submodule K (MatThree K)} (P:L→ₗ[K]Matrix (Fin 3) (Fin 2) K)
    (tau:Module.Dual K L) (ell:Matrix (Fin 2) (Fin 3) K) (U V:MatThree K)
    (hResp:∀ X,V*X.val*U=tau X • (1:MatThree K)-P X*ell)
    (y:Fin 3→K) (hy:Matrix.vecMul y V=0) (X:L) :
    Matrix.vecMul (Matrix.vecMul y (P X)) ell=tau X • y := by
  have h:=congrArg (fun M:MatThree K=>Matrix.vecMul y M) (hResp X)
  rw [←Matrix.vecMul_vecMul,←Matrix.vecMul_vecMul,hy,Matrix.zero_vecMul,Matrix.zero_vecMul,
    Matrix.vecMul_sub,Matrix.vecMul_smul,Matrix.vecMul_one,←Matrix.vecMul_vecMul] at h
  exact (sub_eq_zero.mp h.symm).symm

theorem n17_high_response_row
    {L:Submodule K (MatThree K)} (P:L→ₗ[K]Matrix (Fin 3) (Fin 2) K)
    (tau:Module.Dual K L) (ell:Matrix (Fin 2) (Fin 3) K) (U V:MatThree K)
    (hResp:∀ X,V*X.val*U=tau X • (1:MatThree K)-P X*ell)
    (y:Fin 3→K) (hy0:y≠0) (hy:Matrix.vecMul y V=0)
    (X0:L) (h0:tau X0=1) (hell:ell.rank=2) :
    ∃ w:Fin 2→K,w≠0 ∧ Matrix.vecMul w ell=y ∧
      ∀ X,Matrix.vecMul y (P X)=tau X • w := by
  let w:=Matrix.vecMul y (P X0)
  have hw:Matrix.vecMul w ell=y:=by simpa [w,h0] using n17_left_null_response P tau ell U V hResp y hy X0
  have hw0:w≠0:=fun he=>hy0 (by rw [he,Matrix.zero_vecMul] at hw;exact hw.symm)
  have hi:Function.Injective ell.transpose.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have h:=ell.transpose.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin,Matrix.rank_transpose,hell,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
    omega
  refine ⟨w,hw0,hw,?_⟩
  intro X
  apply hi
  change ell.transpose.mulVec (Matrix.vecMul y (P X))=ell.transpose.mulVec (tau X • w)
  rw [Matrix.mulVec_transpose,Matrix.mulVec_transpose,Matrix.smul_vecMul,hw]
  exact n17_left_null_response P tau ell U V hResp y hy X

theorem n17_low_response_row
    {L:Submodule K (MatThree K)} (P:L→ₗ[K]Matrix (Fin 3) (Fin 2) K)
    (tau:Module.Dual K L) (ell:Matrix (Fin 2) (Fin 3) K) (U V:MatThree K)
    (hResp:∀ X,V*X.val*U=tau X • (1:MatThree K)-P X*ell)
    (y:Fin 3→K) (hy0:y≠0) (hy:Matrix.vecMul y V=0)
    (X0:L) (h0:tau X0=1) (hell:ell.rank≤1) :
    ∃ v:Fin 2→K,v≠0 ∧ ell=Matrix.vecMulVec v y ∧
      ∀ X,dotProduct (Matrix.vecMul y (P X)) v=tau X := by
  have he:Matrix.vecMul (Matrix.vecMul y (P X0)) ell=y:=by simpa [h0] using n17_left_null_response P tau ell U V hResp y hy X0
  have he0:ell≠0:=fun hz=>hy0 (by rw [hz,Matrix.vecMul_zero] at he;exact he.symm)
  obtain ⟨v,r,hv,hr,heq⟩:=matrix_rank_one_outer ell he0 (by rw [Matrix.finrank_range_mulVecLin];exact hell)
  let c:=dotProduct (Matrix.vecMul y (P X0)) v
  have hc:c • r=y := by rw [heq,Matrix.vecMul_vecMulVec] at he;exact he
  have hc0:c≠0:=fun h=>hy0 (by rw [h,zero_smul] at hc;exact hc.symm)
  let v':Fin 2→K:=c⁻¹ • v
  have heq':ell=Matrix.vecMulVec v' y := by
    rw [heq,←hc,show v'=c⁻¹ • v from rfl,Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,smul_smul,inv_mul_cancel₀ hc0,one_smul]
  refine ⟨v',smul_ne_zero (inv_ne_zero hc0) hv,heq',?_⟩
  intro X
  have h:=n17_left_null_response P tau ell U V hResp y hy X
  rw [heq',Matrix.vecMul_vecMulVec] at h
  obtain ⟨i,hi⟩:=M3Pointcap.exists_nonzero_coord hy0
  have hh:=congrFun h i
  simp only [Pi.smul_apply,smul_eq_mul] at hh
  exact mul_right_cancel₀ hi hh

set_option pp.fullNames true
#print axioms matrix_rank_two_left_null
#print axioms n17_left_null_response
#print axioms n17_high_response_row
#print axioms n17_low_response_row
end M3Integration
