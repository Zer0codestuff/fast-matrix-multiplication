import N17RankOneResponseKernel
set_option maxHeartbeats 600000

/-! A trace-free terminal for low-rank inactive factors in n17.
If one response is always rank≤1, then on its coefficient hyperplane
the two-column response bank maps into a fixed one-line column bank.
A kernel vector contradicts all sites being singular. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K J:Type*} [Field K] [IsAlgClosed K] [Fintype J] [DecidableEq J]

theorem n17_no_always_rankOne_response
    (L:Submodule K (MatThree K)) (hL:Module.finrank K L=4)
    (P:L→ₗ[K] Matrix (Fin 3) (Fin 2) K) (coord:L≃ₗ[K](J→K))
    (ell:J→Matrix (Fin 2) (Fin 3) K) (U V:J→MatThree K)
    (hResp:∀ j X,V j*X.val*U j=coord X j • (1:MatThree K)-P X*ell j)
    (hNoFull:∀ j,(U j).det=0∨(V j).det=0) (j:J)
    (hLow:∀ X:L,(V j*X.val*U j).rank≤1) : False := by
  classical
  obtain ⟨he2,hAll⟩:=n17_always_rankOne_product L P coord ell j (fun X=>by rw [←hResp];exact hLow X)
  obtain ⟨X,hX0,hPX⟩:=n17_rankOne_response_has_kernel L hL P coord ell j he2 hAll
  have hcoord:coord X≠0:=fun he=>hX0 (coord.injective (he.trans (map_zero coord).symm))
  obtain ⟨k,hk⟩:=M3Pointcap.exists_nonzero_coord hcoord
  have hh:=hResp k X
  rw [hPX,Matrix.zero_mul,sub_zero] at hh
  have hdet:=congrArg Matrix.det hh
  have hleft:(V k*X.val*U k).det=0 := by
    rw [Matrix.det_mul,Matrix.det_mul]
    rcases hNoFull k with h|h <;> simp [h]
  rw [hleft,Matrix.det_smul,Matrix.det_one,mul_one] at hdet
  exact (pow_ne_zero _ hk) hdet.symm

theorem n17_no_rankOne_factor
    (L:Submodule K (MatThree K)) (hL:Module.finrank K L=4)
    (P:L→ₗ[K] Matrix (Fin 3) (Fin 2) K) (coord:L≃ₗ[K](J→K))
    (ell:J→Matrix (Fin 2) (Fin 3) K) (U V:J→MatThree K)
    (hResp:∀ j X,V j*X.val*U j=coord X j • (1:MatThree K)-P X*ell j)
    (hNoFull:∀ j,(U j).det=0∨(V j).det=0) (j:J) : 2≤(U j).rank ∧ 2≤(V j).rank := by
  constructor
  · by_contra! h
    apply n17_no_always_rankOne_response L hL P coord ell U V hResp hNoFull j
    intro X
    exact (Matrix.rank_mul_le_right _ _).trans (by omega)
  · by_contra! h
    apply n17_no_always_rankOne_response L hL P coord ell U V hResp hNoFull j
    intro X
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans (by omega))

set_option pp.fullNames true
#print axioms n17_no_always_rankOne_response
#print axioms n17_no_rankOne_factor
end M3Integration
