import CommonImageShiftTerminal
import NativeInactiveOneRelationResponse
import N17ScalarShift

/-! A constant-rank-two common-image normal plane inside the
one-relation response bank forces every inactive U factor singular.
Zero relation coordinates are handled using the linear section,
and nonzero coordinates by the fixed eigenrow argument. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K J:Type*} [Field K] [IsAlgClosed K] [Fintype J] [DecidableEq J]
variable {d:Nat}

theorem oneRelation_commonImage_inactive_singular
    (L M:Submodule K (MatThree K)) (hML:M≤L) (hM:Module.finrank K M=2)
    (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H=2)
    (hImage:∀ X:M,X≠0→X.val.mulVecLin.range=H)
    (bank:(J→K)→ₗ[K]L) (sigma:L→ₗ[K](J→K)) (hsec:Function.RightInverse sigma bank)
    (mu:J→K) (hmu:mu≠0) (hker:bank.ker=K∙mu)
    (P:L→ₗ[K]Matrix (Fin 3) (Fin d) K) (hd:d≤1)
    (hP:∀ X:M,P ⟨X.val,hML X.property⟩=0)
    (ell:J→Matrix (Fin d) (Fin 3) K) (Z:L→MatThree K) (U V:J→MatThree K)
    (hResp:∀ j X,V j*X.val*U j=sigma X j • (1:MatThree K)+mu j • Z X-P X*ell j) :
    ∀ j,(U j).rank≤2 := by
  let e:M→ₗ[K]L:=Submodule.inclusion hML
  have he:Function.Injective e:=fun X Y h=>Subtype.ext (congrArg (fun z:L=>z.val) h)
  have hMResp(k:J)(X:M):V k*X.val*U k=sigma (e X) k • (1:MatThree K)+mu k • Z (e X) := by
    have hh:=hResp k (e X)
    have hzero:P (e X)=0:=hP X
    rw [hzero,Matrix.zero_mul,sub_zero] at hh
    exact hh
  have hMuZero(k:J)(hk:mu k=0)(X:M):sigma (e X) k=0 := by
    by_cases hz:X=0
    · simp [hz]
    · by_contra hn
      have hh:=hMResp k X
      rw [hk,zero_smul,add_zero] at hh
      have hR:X.val.rank=2:=by rw [←Matrix.finrank_range_mulVecLin,hImage X hz,hH]
      have hdet:X.val.det=0:=by
        by_contra he
        have h:=Matrix.rank_of_det_ne_zero he
        rw [hR,Fintype.card_fin] at h
        omega
      have h:=congrArg Matrix.det hh
      rw [Matrix.det_mul,Matrix.det_mul,hdet,mul_zero,zero_mul,Matrix.det_smul,Matrix.det_one,mul_one] at h
      exact pow_ne_zero _ hn h.symm
  have hNonzeroSite:∀ k:J,mu k≠0→(U k).rank≤2 := by
    let J':={k:J // mu k≠0}
    let lam:J'→Module.Dual K M:=fun k=>(mu k.val)⁻¹ • ((LinearMap.proj k.val).comp (sigma.comp e))
    let Z':M→MatThree K:=Z ∘ e
    let U':J'→MatThree K:=fun k=>(mu k.val)⁻¹ • U k.val
    let V':J'→MatThree K:=fun k=>V k.val
    have hResp'(k:J')(X:M):V' k*X.val*U' k=Z' X+lam k X • (1:MatThree K) := by
      change V k.val*X.val*((mu k.val)⁻¹ • U k.val)=
        Z (e X)+((mu k.val)⁻¹*sigma (e X) k.val) • (1:MatThree K)
      rw [Matrix.mul_smul,hMResp,smul_add,smul_smul,smul_smul,inv_mul_cancel₀ k.property,one_smul,add_comm]
    have hSeparate:∀ X:M,X≠0→∀ j:J',∃ l:J',lam l X≠lam j X := by
      intro X hX j
      by_contra! h
      have hh: sigma (e X)=lam j X • mu := by
        funext k
        by_cases hk:mu k=0
        · rw [Pi.smul_apply,smul_eq_mul,hk,mul_zero]
          exact hMuZero k hk X
        · have hh:=h ⟨k,hk⟩
          change (mu k)⁻¹*sigma (e X) k=lam j X at hh
          change sigma (e X) k=lam j X*mu k
          rw [←hh]
          field_simp [hk]
      have hmem:sigma (e X)∈bank.ker:=by
        rw [hh,hker]
        exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
      have hzero:=LinearMap.mem_ker.mp hmem
      rw [hsec] at hzero
      exact hX (he (hzero.trans (map_zero e).symm))
    intro k hk
    have hh:=normal_plane_commonImage_shift_noFull M hM H hH hImage lam Z' U' V' hResp' hSeparate ⟨k,hk⟩
    change ((mu k)⁻¹ • U k).rank≤2 at hh
    rwa [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hk))] at hh
  intro j
  by_cases hj:mu j≠0
  · exact hNonzeroSite j hj
  have hj0:mu j=0:=not_ne_iff.mp hj
  have hW:∀ X:M,V j*X.val*U j=0:=by intro X;rw [hMResp,hj0,hMuZero j hj0 X,zero_smul,zero_smul,zero_add]
  by_contra! hu
  have hu3:(U j).rank=3:=by have hh:=Matrix.rank_le_card_width (U j);rw [Fintype.card_fin] at hh;omega
  have hud:=full_rank_three_det_ne_zero (U j) hu3
  obtain ⟨x,hx,hx0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot (show M≠⊥ by intro he;rw [he,finrank_bot] at hM;omega)
  let X:M:=⟨x,hx⟩
  have hX0:X≠0:=fun he=>hx0 (congrArg Subtype.val he)
  have hXr:X.val.rank=2:=by rw [←Matrix.finrank_range_mulVecLin,hImage X hX0,hH]
  have hVr:(V j).rank≤1 := by
    have hh:=hW X
    have h:=congrArg Matrix.rank hh
    rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hud,Matrix.rank_zero] at h
    have hr:=Matrix.rank_mul_ge (V j) X.val
    rw [h,hXr,Fintype.card_fin] at hr
    omega
  let Y:=bank (Pi.single j (1:K))
  have hdif:(Pi.single j (1:K)-sigma Y)∈bank.ker := by
    apply LinearMap.mem_ker.mpr
    rw [map_sub,hsec,sub_self]
  rw [hker] at hdif
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hdif
  have hh:=congrFun hc j
  simp [hj0,Y,Pi.single_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hh
  have hy:sigma Y j=1:=(sub_eq_zero.mp (show 1-sigma Y j=0 from hh.symm)).symm
  have hYresp:=hResp j Y
  rw [hj0,zero_smul,add_zero,hy,one_smul] at hYresp
  have hsmall:(V j*Y.val*U j).rank≤1:=(Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans hVr)
  have hPell:(P Y*ell j).rank≤1:=(Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans (by simpa using hd))
  have hId:(V j*Y.val*U j)+(P Y*ell j)=(1:MatThree K):=by rw [hYresp,sub_add_cancel]
  have hbad:=matrix_three_rank_add_le (V j*Y.val*U j) (P Y*ell j)
  rw [hId,Matrix.rank_one,Fintype.card_fin] at hbad
  omega

set_option pp.fullNames true
#print axioms oneRelation_commonImage_inactive_singular
end M3Integration
