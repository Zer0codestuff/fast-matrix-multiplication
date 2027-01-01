import N17NoJointFull
import ConductorResponses

/-! Unique projective rank-one normal in a two-column n17 response
family. A linear combination of high response rows would be a left
inverse at one normal and kill the full two-column range at another. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter Module
variable {K J:Type*} [Field K] [IsAlgClosed K] [Fintype J] [DecidableEq J]

theorem rank_neg_three (M:MatThree K) : (-M).rank=M.rank := by
  rw [←neg_one_smul K M,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr one_ne_zero))]

theorem n17_rankone_high_row_identity
    (L:Submodule K (MatThree K)) (P:L→ₗ[K] Matrix (Fin 3) (Fin 2) K)
    (coord:L≃ₗ[K](J→K)) (ell:J→Matrix (Fin 2) (Fin 3) K) (U V:J→MatThree K)
    (hResp:∀ j X,V j*X.val*U j=coord X j • (1:MatThree K)-P X*ell j)
    (X:L) (hX:X≠0) (hRank:X.val.rank≤1) :
    (P X).rank=2 ∧
      (∀ j,(ell j).rank=2↔coord X j≠0) ∧
      ∀ j,(ell j).rank=2→ell j*P X=coord X j • (1:Matrix (Fin 2) (Fin 2) K) := by
  have hr(j:J):(coord X j • (1:MatThree K)-P X*ell j).rank≤1 := by
    rw [←hResp j X]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hRank)
  have hcoord:coord X≠0:=fun h=>hX (coord.injective (h.trans (map_zero coord).symm))
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hcoord
  have hP: (P X).rank=2:=(shift_rank_one_response_product (P X) (ell j) (coord X j) hj (hr j)).1
  refine ⟨hP,?_ ,?_⟩
  · intro j
    constructor
    · intro he hz
      have hh:=hr j
      rw [hz,zero_smul,zero_sub,rank_neg_three] at hh
      have h:=Matrix.rank_mul_ge (P X) (ell j)
      rw [hP,he,Fintype.card_fin] at h
      omega
    · intro hj
      exact (shift_rank_one_response_product (P X) (ell j) (coord X j) hj (hr j)).2.1
  · intro j he
    have hj:coord X j≠0 := by
      intro hz
      have hh:=hr j
      rw [hz,zero_smul,zero_sub,rank_neg_three] at hh
      have h:=Matrix.rank_mul_ge (P X) (ell j)
      rw [hP,he,Fintype.card_fin] at h
      omega
    exact (shift_rank_one_response_product (P X) (ell j) (coord X j) hj (hr j)).2.2

theorem n17_unique_rankone_normal
    (L:Submodule K (MatThree K)) (P:L→ₗ[K] Matrix (Fin 3) (Fin 2) K)
    (coord:L≃ₗ[K](J→K)) (ell:J→Matrix (Fin 2) (Fin 3) K) (U V:J→MatThree K)
    (hResp:∀ j X,V j*X.val*U j=coord X j • (1:MatThree K)-P X*ell j)
    (X Y:L) (hX:X≠0) (hY:Y≠0) (hRankX:X.val.rank≤1) (hRankY:Y.val.rank≤1) :
    Y∈K∙X := by
  classical
  by_contra hn
  have hnX:X∉K∙Y := by
    intro h
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
    have hc0:c≠0:=by intro hz;apply hX;simpa [hz] using hc.symm
    apply hn
    refine Submodule.mem_span_singleton.mpr ⟨c⁻¹,?_⟩
    rw [←hc,smul_smul,inv_mul_cancel₀ hc0,one_smul]
  obtain ⟨f,hf,hker⟩:=Submodule.exists_le_ker_of_notMem hnX
  let f':Module.Dual K L:=(f X)⁻¹ • f
  have hfX:f' X=1 := by change (f X)⁻¹*f X=1;exact inv_mul_cancel₀ hf
  have hfY:f' Y=0 := by
    have h:f Y=0:=LinearMap.mem_ker.mp (hker (Submodule.mem_span_singleton_self _))
    simp [f',h]
  obtain ⟨c,hc⟩:=dotLin_surjective (f'.comp coord.symm.toLinearMap)
  have hcx:dotProduct c (coord X)=1 := by
    have h:=congrArg (fun g:Module.Dual K (J→K)=>g (coord X)) hc
    change dotProduct c (coord X)=f' (coord.symm (coord X)) at h
    rwa [LinearEquiv.symm_apply_apply,hfX] at h
  have hcy:dotProduct c (coord Y)=0 := by
    have h:=congrArg (fun g:Module.Dual K (J→K)=>g (coord Y)) hc
    change dotProduct c (coord Y)=f' (coord.symm (coord Y)) at h
    rwa [LinearEquiv.symm_apply_apply,hfY] at h
  obtain ⟨hPX,hXhigh,hXeq⟩:=n17_rankone_high_row_identity L P coord ell U V hResp X hX hRankX
  obtain ⟨hPY,hYhigh,hYeq⟩:=n17_rankone_high_row_identity L P coord ell U V hResp Y hY hRankY
  let c':J→K:=fun j=>if (ell j).rank=2 then c j else 0
  let S:Matrix (Fin 2) (Fin 3) K:=∑ j,c' j • ell j
  have hS (Z:L) (hhigh:∀ j,(ell j).rank=2↔coord Z j≠0)
      (heq:∀ j,(ell j).rank=2→ell j*P Z=coord Z j • (1:Matrix (Fin 2) (Fin 2) K)) :
      S*P Z=dotProduct c (coord Z) • (1:Matrix (Fin 2) (Fin 2) K) := by
    simp only [S,Matrix.sum_mul,dotProduct,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj:(ell j).rank=2
    · change ((if (ell j).rank=2 then c j else 0) • ell j)*P Z=(c j*coord Z j) • (1:Matrix (Fin 2) (Fin 2) K)
      rw [if_pos hj,Matrix.smul_mul,heq j hj,smul_smul]
    · have h0:coord Z j=0:=by by_contra hh;exact hj ((hhigh j).mpr hh)
      simp [c',hj,h0]
  have hSX:S*P X=1:=by rw [hS X hXhigh hXeq,hcx,one_smul]
  have hSY:S*P Y=0:=by rw [hS Y hYhigh hYeq,hcy,zero_smul]
  have hS2:2≤S.rank := by
    have h:=Matrix.rank_mul_le_left S (P X)
    rw [hSX,Matrix.rank_one,Fintype.card_fin] at h
    exact h
  have hbad:=Matrix.rank_add_rank_le_card_of_mul_eq_zero hSY
  rw [hPY,Fintype.card_fin] at hbad
  omega

set_option pp.fullNames true
#print axioms n17_rankone_high_row_identity
#print axioms n17_unique_rankone_normal
end M3Integration
