import N17ScalarShift
import ThreeDimPairRankOne

/-! A rank-two response family on a four-dimensional normal bank cannot
have a joint-full inactive site. Uses actual 3-by-2 pair-space rank-one
intersection via the eigenvector argument, not projective dimension. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3PlaneFilter Module
variable {K:Type*} [Field K] [IsAlgClosed K]

def twoColumnPair : Matrix (Fin 3) (Fin 2) K→ₗ[K] ((Fin 3→K)×(Fin 3→K)) where
  toFun M:=(fun p=>M p 0,fun p=>M p 1)
  map_add' A B:=rfl
  map_smul' c A:=rfl

theorem twoColumnPair_injective : Function.Injective (twoColumnPair (K:=K)) := by
  intro A B he
  ext p q
  fin_cases q
  · exact congrFun (congrArg Prod.fst he) p
  · exact congrFun (congrArg Prod.snd he) p

theorem twoColumnPair_rankone (M:Matrix (Fin 3) (Fin 2) K)
    (h:(twoColumnPair M).1=0 ∨ ∃ c:K,(twoColumnPair M).2=c • (twoColumnPair M).1) : M.rank≤1 := by
  rcases h with hz|⟨c,hc⟩
  · have he:M=Matrix.vecMulVec (twoColumnPair M).2 ![0,1] := by
      ext i j
      fin_cases j
      · have hh:=congrFun hz i
        change M i 0=0 at hh
        change M i 0=M i 1*0
        simpa using hh
      · change M i 1=M i 1*1
        simp
    rw [he]
    exact Matrix.rank_vecMulVec_le _ _
  · have he:M=Matrix.vecMulVec (twoColumnPair M).1 ![1,c] := by
      ext i j
      fin_cases j
      · change M i 0=M i 0*1
        simp
      · have hh:=congrFun hc i
        change M i 1=c*M i 0 at hh
        change M i 1=M i 0*c
        exact hh.trans (mul_comm _ _)
    rw [he]
    exact Matrix.rank_vecMulVec_le _ _

theorem rankone_response_on_hyperplane
    (L:Submodule K (MatThree K)) (hL:Module.finrank K L=4)
    (P:L→ₗ[K] Matrix (Fin 3) (Fin 2) K) (tau:Module.Dual K L) :
    ∃ X:L,X≠0 ∧ tau X=0 ∧ (P X).rank≤1 := by
  let H:=tau.ker
  have hH:3≤Module.finrank K H := by
    have h:=tau.finrank_range_add_finrank_ker
    have hmax:=Submodule.finrank_le tau.range
    rw [Module.finrank_self] at hmax
    change Module.finrank K tau.range+Module.finrank K H=Module.finrank K L at h
    rw [hL] at h
    omega
  let f:H→ₗ[K]((Fin 3→K)×(Fin 3→K)):=(twoColumnPair.comp P).comp H.subtype
  by_cases hk:f.ker=⊥
  · have hinj:Function.Injective f := by
      intro x y he
      have hsub:f (x-y)=0:=(f.map_sub x y).trans (sub_eq_zero.mpr he)
      have hh:x-y∈f.ker:=hsub
      rw [hk,Submodule.mem_bot] at hh
      exact sub_eq_zero.mp hh
    have hdim:=LinearMap.finrank_range_of_inj hinj
    have hdim':3≤Module.finrank K f.range:=hH.trans_eq hdim.symm
    obtain ⟨y,hy,hy0,hr⟩:=threeDim_pair_space_has_rankone f.range (by simp) hdim'
    obtain ⟨x,hx⟩:=hy
    refine ⟨x.val,?_,x.property,?_⟩
    · intro hz
      exact hy0 (by rw [←hx];simp only [show x=0 from Subtype.ext hz,map_zero])
    · apply twoColumnPair_rankone
      change twoColumnPair (P x.val)=y at hx
      rwa [hx]
  · obtain ⟨x,hx,hx0⟩:=(Submodule.ne_bot_iff _).mp hk
    have hz:P x.val=0:=by
      apply twoColumnPair_injective
      change twoColumnPair (P x.val)=twoColumnPair 0
      rw [map_zero]
      exact hx
    exact ⟨x.val,fun h=>hx0 (Subtype.ext h),x.property,by simp [hz]⟩

theorem n17_no_joint_full_response
    {J:Type*} (L:Submodule K (MatThree K)) (hL:Module.finrank K L=4)
    (P:L→ₗ[K] Matrix (Fin 3) (Fin 2) K)
    (tau:J→Module.Dual K L) (hsep:∀ X:L,X≠0→∃ j:J,tau j X≠0)
    (ell:J→Matrix (Fin 2) (Fin 3) K) (U V:J→MatThree K)
    (hResp:∀ j X,V j*X.val*U j=tau j X • (1:MatThree K)-P X*ell j) :
    ∀ j, (U j).det=0 ∨ (V j).det=0 := by
  intro j
  by_contra! hfull
  obtain ⟨X,hX,htau,hP⟩:=rankone_response_on_hyperplane L hL P (tau j)
  have he:=hResp j X
  rw [htau,zero_smul,zero_sub] at he
  have hRank:X.val.rank≤1 := by
    have h:=congrArg Matrix.rank he
    rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hfull.1,Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hfull.2] at h
    have hneg:(-(P X*ell j)).rank=(P X*ell j).rank := by
      rw [←neg_one_smul K (P X*ell j),Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr one_ne_zero))]
    rw [h,hneg]
    exact (Matrix.rank_mul_le_left _ _).trans hP
  obtain ⟨k,hk⟩:=hsep X hX
  have hr:(tau k X • (1:MatThree K)-P X*ell k).rank≤1 := by
    rw [←hResp k X]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hRank)
  have h:=shift_rank_one_response_product (P X) (ell k) (tau k X) hk hr
  omega

set_option pp.fullNames true
#print axioms twoColumnPair_rankone
#print axioms rankone_response_on_hyperplane
#print axioms n17_no_joint_full_response
end M3Integration
