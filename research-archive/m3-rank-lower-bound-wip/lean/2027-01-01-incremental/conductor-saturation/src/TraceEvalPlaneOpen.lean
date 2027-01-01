import GenericEvalPlaneOpen
import SecondZeroSubcodeCapacity
/-! Simultaneous generic evaluation-rank-three preservation for all
literal trace-annihilator banks, needed only in minimal t=2. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Native
variable {K I : Type*} [Field K] [Infinite K] [Fintype I]

theorem finite_evalPlane_open (L : I→Submodule K (Matrix (Fin 3) (Fin 3) K)) :
    ∃ g : MvPolynomial (Fin 3) K, g≠0 ∧ ∀ eta, MvPolynomial.eval eta g≠0 →
      ∀ G : I, Module.finrank K (evalOn (L G) eta).range ≤ 2 →
        ∀ x : V3 K, Module.finrank K (evalOn (L G) x).range ≤ 2 := by
  classical
  let J := {G : I // ∃ x : V3 K, 3 ≤ Module.finrank K (evalOn (L G) x).range}
  have hx (j : J) : ∃ x : V3 K, 3 ≤ Module.finrank K (evalOn (L j.val) x).range := j.property
  choose x hx using hx
  have hpre (j : J) (k : Fin 3) : ∃ X : L j.val,
      evalOn (L j.val) (x j) X = Pi.single k (1 : K) := by
    let R := (evalOn (L j.val) (x j)).range
    have hR : Module.finrank K R = 3 := by
      have hb := Submodule.finrank_mono (show R ≤ ⊤ from le_top)
      rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hb
      exact le_antisymm hb (hx j)
    have he : R = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
      exact hR
    have hh : (Pi.single k (1:K) : V3 K) ∈ R := by
      rw [he]
      exact Submodule.mem_top
    exact hh
  choose A hA using hpre
  let f : J → MvPolynomial (Fin 3) K :=
    fun j => evalDetPolynomial (fun k => (A j k).val)
  have hf (j : J) : f j≠0 := by
    intro hz
    have he := congrArg (MvPolynomial.eval (x j)) hz
    change MvPolynomial.eval (x j) (evalDetPolynomial (fun k => (A j k).val)) = 0 at he
    rw [evalDetPolynomial_eval] at he
    have hi : Matrix.of (fun p k => (A j k).val.mulVec (x j) p) = (1:Matrix (Fin 3) (Fin 3) K) := by
      apply Matrix.ext
      intro p k
      have hh := congrFun (hA j k) p
      change (A j k).val.mulVec (x j) p = (Pi.single k (1:K) : V3 K) p at hh
      simpa [Matrix.one_apply,Pi.single_apply] using hh
    rw [hi,Matrix.det_one] at he
    exact one_ne_zero he
  obtain ⟨g,hg,hgood⟩ := MMRank.polynomial_open_finset f hf
  refine ⟨g,hg,fun eta heta G hsmall y => ?_⟩
  by_contra! hy
  let j : J := ⟨G,⟨y,hy⟩⟩
  have hn := hgood eta heta j
  change MvPolynomial.eval eta (evalDetPolynomial (fun k => (A j k).val)) ≠ 0 at hn
  rw [evalDetPolynomial_eval] at hn
  let B : Matrix (Fin 3) (Fin 3) K := Matrix.of (fun p k => (A j k).val.mulVec eta p)
  have hr : B.rank = 3 := by simpa [B] using Matrix.rank_of_det_ne_zero hn
  have hle : B.mulVecLin.range ≤ (evalOn (L G) eta).range := by
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro z ⟨k,rfl⟩
    exact ⟨A j k,rfl⟩
  have hd := Submodule.finrank_mono hle
  rw [Matrix.finrank_range_mulVecLin,hr] at hd
  omega

theorem MatrixTape.traceAnnihilator_evalPlane_open (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) :
    ∃ p:MvPolynomial (Fin 3) K,p≠0 ∧ ∀ eta,MvPolynomial.eval eta p≠0→
      ∀ G:Finset I,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤2→
        ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤2 := by
  classical
  exact finite_evalPlane_open (fun G:Finset I=>traceAnnihilator (activeV T G))

#print axioms finite_evalPlane_open
#print axioms MatrixTape.traceAnnihilator_evalPlane_open
end M3Foundation
