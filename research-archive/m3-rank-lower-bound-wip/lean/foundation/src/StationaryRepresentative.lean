import ConductorIdentities
import PhysicalBound
/-! Reciprocity turns a stationary coordinate word into the literal
rank-one physical test with its first factor given by the evaluation. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty Q]

theorem MatrixTape.BrentExact.stationary_rep_outer
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q→K) (heta : eta≠0) (u₀ : P→K)
    (h1 : ∀ j,T.maskLin eta u₀ j=1)
    (d : I→K) (hd : d∈T.conductorD eta) (i : I) (hi : d i≠0)
    (hclass : ∀ j,d j≠0→∀ u,T.maskLin eta u j=T.maskLin eta u i) :
    ∃ b : S→K,b≠0 ∧ T.gamma (Matrix.vecMulVec ((T.U i).mulVec eta) b)=d := by
  classical
  obtain ⟨C,hC⟩ := T.exists_conductor_rep eta d hd
  have hCu₀ : T.gamma (C u₀)=d := by
    funext j
    rw [hC,h1,one_mul]
  have hCeq (u : P→K) : C u=T.maskLin eta u i • C u₀ := by
    apply h.gammaLin_injective
    rw [map_smul]
    funext j
    change T.gamma (C u) j=T.maskLin eta u i*T.gamma (C u₀) j
    rw [hC,hCu₀]
    by_cases hj : d j=0
    · simp [hj]
    · rw [hclass j hj u]
  let a := (T.U i).mulVec eta
  let b := Matrix.vecMul u₀ (C u₀)
  have he : C u₀=Matrix.vecMulVec a b := by
    ext p s
    have hh := h.conductor_reciprocity eta heta d C hC u₀ (Pi.single p 1)
    rw [hCeq (Pi.single p 1),T.maskLin_dot,single_dotProduct,one_mul,Matrix.vecMul_smul] at hh
    have hp := congrFun hh s
    change (Matrix.vecMul (Pi.single p 1) (C u₀)) s=a p*b s at hp
    simpa [Matrix.single_one_vecMul,Matrix.vecMulVec_apply] using hp
  have hb : b≠0 := by
    intro hb0
    have hC0 : C u₀=0 := by rw [he,hb0]; ext p s; simp [Matrix.vecMulVec_apply]
    rw [hC0] at hCu₀
    exact hi (by rw [← hCu₀]; simp [MatrixTape.gamma])
  refine ⟨b,hb,?_⟩
  rw [← he]
  exact hCu₀

#print axioms MatrixTape.BrentExact.stationary_rep_outer
end M3Foundation
