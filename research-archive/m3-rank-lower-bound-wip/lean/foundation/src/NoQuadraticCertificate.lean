import QuadraticTwoPlane
import ConductorPlaneGeometry
/-! Final physical-plane dimension contradiction, isolated from graph
correction and conductor bookkeeping. -/
open scoped BigOperators Matrix
namespace M3Pointcap
open M3Foundation M3Native
variable {K P I : Type*} [Field K] [Fintype P] [Fintype I]

theorem projectiveQuad_smul (f g : (P→K)→ₗ[K] K) (T : (P→K)→ₗ[K] (P→K))
    (c : K) (x : P→K) : projectiveQuad f g T (c • x)=c^2*projectiveQuad f g T x := by
  simp only [projectiveQuad,mixedQuad,map_smul,smul_eq_mul]
  ring

theorem eval_square_mem_symmetricColumns (H : Submodule K (P→K)) (a : P→K) (ha : a∈H) :
    Matrix.vecMulVec a a∈symmetricColumns H := by
  refine ⟨by ext i j; simp [Matrix.vecMulVec_apply,mul_comm],?_⟩
  intro q
  have he : (fun p=>Matrix.vecMulVec a a p q)=a q • a := by funext p; simp [Matrix.vecMulVec_apply,mul_comm]
  rw [he]
  exact H.smul_mem _ ha

theorem no_quadratic_plane_certificate
    (hP : Fintype.card P=3)
    (f g : (P→K)→ₗ[K] K) (T : (P→K)→ₗ[K] (P→K))
    (hnz : ∃ v,projectiveQuad f g T v≠0)
    (a : I→P→K) (hz : ∀ i,projectiveQuad f g T (a i)=0)
    (E : Submodule K (Matrix P P K)) (hE : Module.finrank K E=6)
    (H : Submodule K (P→K)) (hH : Module.finrank K H=2)
    (i j k : I) (hHspan : H=(K ∙ a i)⊔(K ∙ a j))
    (hthird : ∃ c d : K,c≠0 ∧ d≠0 ∧ a k=c • a i+d • a j)
    (hsup : E≤symmetricColumns H⊔evalSquareSpan a) : False := by
  classical
  obtain ⟨c,d,hc,hd,hcombo⟩ := hthird
  have hzH : ∀ v∈H,projectiveQuad f g T v=0 := by
    rw [hHspan]
    exact quad_zero_plane f g T (a i) (a j) c d hc hd (hz i) (hz j) (hcombo ▸ hz k)
  have hdim : Module.finrank K (P→K)=3 := by rw [Module.finrank_fintype_fun_eq_card,hP]
  obtain ⟨f',g',hf',hg',hker,hprod⟩ := quad_two_linear_factors f g T H hH hdim hzH hnz
  let H' := g'.ker
  have hH' : Module.finrank K H'=2 := by
    have hh := nonzeroForm_ker_finrank g' hg'
    rw [hdim] at hh
    change Module.finrank K H'+1=3 at hh
    omega
  have hsq : evalSquareSpan a≤symmetricColumns H⊔symmetricColumns H' := by
    apply Submodule.span_le.mpr
    rintro C ⟨i,rfl⟩
    have hh := hz i
    rw [hprod] at hh
    rcases mul_eq_zero.mp hh with h|h
    · exact (le_sup_left : symmetricColumns H≤symmetricColumns H⊔symmetricColumns H') (eval_square_mem_symmetricColumns H (a i) (hker ▸ LinearMap.mem_ker.mpr h))
    · exact (le_sup_right : symmetricColumns H'≤symmetricColumns H⊔symmetricColumns H') (eval_square_mem_symmetricColumns H' (a i) (LinearMap.mem_ker.mpr h))
  have hle := hsup.trans (sup_le le_sup_left hsq)
  have hc := Submodule.finrank_mono hle
  have hh := symmetricColumns_pair_le H H' hH hH' hP
  omega

#print axioms no_quadratic_plane_certificate
end M3Pointcap
