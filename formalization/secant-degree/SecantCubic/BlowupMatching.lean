import SecantCubic.BlowupImage

noncomputable section

namespace SecantCubic

open Finset Matrix Module MvPolynomial
open scoped Kronecker Classical

section HallAndContraction

variable {h l : ℕ}

/-- Hall's perfect matching from `u(A) = h` (Section 9):
for ANY invertible left/right changes `P, Q`, the transformed matrix space `A'_j = Pᴴ A_j Q`
has a perfect bipartite matching `π : Perm (Fin h)` along which every entry has positive
squared mass `∑ j, ‖A'_j (π k) k‖^2 > 0`. -/
theorem hall_matching_of_no_shrunk (A : Fin l → Matrix (Fin h) (Fin h) ℂ)
    (hns : NoShrunkSubspace A) (P Q : Matrix (Fin h) (Fin h) ℂ)
    (hP : IsUnit P) (hQ : IsUnit Q) :
    ∃ π : Equiv.Perm (Fin h), ∀ k : Fin h, ∃ j : Fin l, (P * A j * Q) (π k) k ≠ 0 := by
  let A' (j : Fin l) := P * A j * Q
  let nbr (k : Fin h) : Finset (Fin h) := univ.filter fun i => ∃ j : Fin l, A' j i k ≠ 0
  -- Verify Hall's condition `|S| <= |biUnion S nbr|` for every `S : Finset (Fin h)`!
  have hhall : ∀ S : Finset (Fin h), S.card ≤ (S.biUnion nbr).card := by
    intro S
    -- Let `U_S = span { Q *ᵥ e_k | k ∈ S }` (`dim = |S|` since `Q` is invertible!).
    let eQ (k : Fin h) : Fin h → ℂ := Q *ᵥ Pi.single k 1
    have hli_Q : LinearIndependent ℂ (fun k : S => eQ k.1) := by
      have hQinj := mulVec_injective_iff_isUnit.mpr hQ
      have hli0 : LinearIndependent ℂ (fun k : Fin h => Pi.single k (1 : ℂ)) :=
        Pi.linearIndependent_single_one (Fin h) ℂ
      have hli1 : LinearIndependent ℂ eQ := hli0.map' Q.mulVecLin (LinearMap.ker_eq_bot.mpr hQinj)
      exact hli1.comp Subtype.val Subtype.val_injective
    let U := Submodule.span ℂ (Set.range fun k : S => eQ k.1)
    have hdimU : finrank ℂ U = S.card := by
      rw [finrank_span_eq_card hli_Q, Fintype.card_coe]
    -- `P * (matImage A U)` is contained in the coordinate subspace supported on `S.biUnion nbr`!
    let suppSub : Submodule ℂ (Fin h → ℂ) :=
      { carrier := { v | ∀ i, i ∉ S.biUnion nbr → v i = 0 }
        add_mem' := fun h1 h2 i hi => by simp [h1 i hi, h2 i hi]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c _ hv i hi => by simp [hv i hi] }
    have hmap_le : (matImage A U).map P.mulVecLin ≤ suppSub := by
      unfold matImage
      rw [Submodule.map_iSup]
      refine iSup_le fun j => ?_
      unfold U
      rw [← Submodule.map_comp, Submodule.map_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨⟨k, hk⟩, rfl⟩, rfl⟩ i hi
      change (P *ᵥ (A j *ᵥ (Q *ᵥ Pi.single k 1))) i = 0
      rw [mulVec_mulVec, mulVec_mulVec]
      have hcol : ((P * A j * Q) *ᵥ Pi.single k 1) i = A' j i k := by
        simp [A', mulVec, dotProduct, Pi.single_apply]
      rw [hcol]
      by_contra hne
      exact hi (mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨mem_univ _, j, hne⟩⟩)
    have hdim_supp : finrank ℂ suppSub ≤ (S.biUnion nbr).card := by
      let proj : suppSub →ₗ[ℂ] (↥(S.biUnion nbr) → ℂ) :=
        { toFun := fun v i => v.1 i.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hpinj : Function.Injective proj := by
        intro v₁ v₂ h
        apply Subtype.ext; funext i
        by_cases hi : i ∈ S.biUnion nbr
        · exact congrFun h ⟨i, hi⟩
        · rw [v₁.2 i hi, v₂.2 i hi]
      have hle := LinearMap.finrank_le_finrank_of_injective hpinj
      simpa only [Module.finrank_pi, Fintype.card_coe] using hle
    have hPinj := mulVec_injective_iff_isUnit.mpr hP
    have hdim_img : finrank ℂ ((matImage A U).map P.mulVecLin) = finrank ℂ (matImage A U) :=
      (Submodule.equivMapOfInjective P.mulVecLin hPinj _).finrank_eq.symm
    calc
      S.card = finrank ℂ U := hdimU.symm
      _ ≤ finrank ℂ (matImage A U) := hns U
      _ = finrank ℂ ((matImage A U).map P.mulVecLin) := hdim_img.symm
      _ ≤ finrank ℂ suppSub := Submodule.finrank_mono hmap_le
      _ ≤ (S.biUnion nbr).card := hdim_supp
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp hhall
  let π : Equiv.Perm (Fin h) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf_inj, rfl⟩)
  exact ⟨π, fun k => (mem_filter.mp (hf_mem k)).2⟩

/-- Determinant contraction polynomial (Section 9):
given `ht = h * t` positions labeled by generator `j_s`, left group `u_s`, right group `v_s`,
form `det(∑_s X s • (A (j_s) ⊗ E_{u_s, v_s}))` in `MvPolynomial (Fin (h * t)) ℂ`. -/
def contractionDetPoly {t : ℕ} (A : Fin l → Matrix (Fin h) (Fin h) ℂ)
    (js : Fin (h * t) → Fin l) (us vs : Fin (h * t) → Fin t) :
    MvPolynomial (Fin (h * t)) ℂ :=
  (Matrix.of fun (r c : Fin h × Fin t) =>
    ∑ s : Fin (h * t),
      if us s = r.2 ∧ vs s = c.2 then C (A (js s) r.1 c.1) * X s else 0).det

/-- Expand the square-free coefficient using a row permutation and a bijection
from columns to variables. The two selectors enforce the prescribed groups. -/
theorem contractionDetPoly_multilinear_coeff {t : ℕ} (A : Fin l → Matrix (Fin h) (Fin h) ℂ)
    (js : Fin (h * t) → Fin l) (us vs : Fin (h * t) → Fin t) :
    (contractionDetPoly A js us vs).coeff (∑ s : Fin (h * t), Finsupp.single s 1) =
    ∑ σ : Equiv.Perm (Fin h × Fin t),
      (Equiv.Perm.sign σ : ℂ) *
      ∑ β : { f : Fin h × Fin t → Fin (h * t) // Function.Bijective f },
        ∏ c : Fin h × Fin t,
          if us (β.1 c) = (σ c).2 ∧ vs (β.1 c) = c.2 then A (js (β.1 c)) (σ c).1 c.1 else 0 := by
  let mAll : Fin (h * t) →₀ ℕ := ∑ s : Fin (h * t), Finsupp.single s 1
  unfold contractionDetPoly
  rw [Matrix.det_apply', MvPolynomial.coeff_sum]
  refine sum_congr rfl fun σ _ => ?_
  have hcast : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin (h * t)) ℂ) =
      C ((Equiv.Perm.sign σ : ℤ) : ℂ) := by simp
  rw [hcast, MvPolynomial.coeff_C_mul]
  congr 1
  simp only [Matrix.of_apply]
  -- Expand the product of sums over `c : Fin h × Fin t` using `Fintype.prod_sum`!
  rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
  -- Each function `f : Fin h × Fin t -> Fin (h * t)` gives a monomial with exponent `∑ c, single (f c) 1`.
  -- That exponent equals `mAll` iff `f` is bijective!
  have hterm : ∀ f : Fin h × Fin t → Fin (h * t),
      (∏ c : Fin h × Fin t,
        if us (f c) = (σ c).2 ∧ vs (f c) = c.2 then
          C (A (js (f c)) (σ c).1 c.1) * X (f c)
        else 0).coeff mAll =
      if Function.Bijective f then
        ∏ c : Fin h × Fin t,
          if us (f c) = (σ c).2 ∧ vs (f c) = c.2 then A (js (f c)) (σ c).1 c.1 else 0
      else 0 := by
    intro f
    by_cases hcond : ∀ c : Fin h × Fin t, us (f c) = (σ c).2 ∧ vs (f c) = c.2
    · have hprod_lhs : (∏ c : Fin h × Fin t,
          if us (f c) = (σ c).2 ∧ vs (f c) = c.2 then
            C (A (js (f c)) (σ c).1 c.1) * X (f c)
          else 0) =
          monomial (∑ c : Fin h × Fin t, Finsupp.single (f c) 1)
            (∏ c : Fin h × Fin t, A (js (f c)) (σ c).1 c.1) := by
        have h1 : ∀ c : Fin h × Fin t,
            (if us (f c) = (σ c).2 ∧ vs (f c) = c.2 then
              C (A (js (f c)) (σ c).1 c.1) * X (f c)
            else 0) = monomial (Finsupp.single (f c) 1) (A (js (f c)) (σ c).1 c.1) := fun c => by
          rw [ite_eq_left (hcond c), MvPolynomial.X, C_mul_monomial, mul_one]
        rw [prod_congr rfl fun c _ => h1 c]
        clear h1
        have hpm : ∀ (S : Finset (Fin h × Fin t)),
            (∏ c ∈ S, monomial (Finsupp.single (f c) 1) (A (js (f c)) (σ c).1 c.1)) =
            monomial (∑ c ∈ S, Finsupp.single (f c) 1) (∏ c ∈ S, A (js (f c)) (σ c).1 c.1) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp [monomial_zero']
          | @insert c S hc ih =>
            rw [prod_insert hc, sum_insert hc, prod_insert hc, ih, monomial_mul_monomial]
        exact hpm univ
      rw [hprod_lhs, MvPolynomial.coeff_monomial]
      have hprod_rhs : (∏ c : Fin h × Fin t,
          if us (f c) = (σ c).2 ∧ vs (f c) = c.2 then A (js (f c)) (σ c).1 c.1 else 0) =
          ∏ c : Fin h × Fin t, A (js (f c)) (σ c).1 c.1 :=
        prod_congr rfl fun c _ => ite_eq_left (hcond c)
      rw [hprod_rhs]
      have hiff : (∑ c : Fin h × Fin t, Finsupp.single (f c) 1) = mAll ↔ Function.Bijective f := by
        have hcard_eq : Fintype.card (Fin h × Fin t) = Fintype.card (Fin (h * t)) := by
          simp [Fintype.card_prod]
        rw [Fintype.bijective_iff_surjective_and_card, and_iff_left hcard_eq]
        constructor
        · intro heq s
          have hs := congrArg (fun g : Fin (h * t) →₀ ℕ => g s) heq
          simp only [mAll] at hs
          by_contra hn
          have hnone : ∀ c, s ≠ f c := fun c h => hn ⟨c, h.symm⟩
          simp [hnone] at hs
        · intro hsurj
          have hbij : Function.Bijective f :=
            (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard_eq⟩
          exact Equiv.sum_comp (Equiv.ofBijective f hbij) (fun s => Finsupp.single s 1)
      simp only [eq_comm (a := mAll), hiff]
    · obtain ⟨c₀, hc₀⟩ := not_forall.mp hcond
      have h0_lhs : (∏ c : Fin h × Fin t,
          if us (f c) = (σ c).2 ∧ vs (f c) = c.2 then
            C (A (js (f c)) (σ c).1 c.1) * X (f c)
          else 0) = 0 :=
        Finset.prod_eq_zero (mem_univ c₀) (ite_eq_right hc₀)
      have h0_rhs : (∏ c : Fin h × Fin t,
          if us (f c) = (σ c).2 ∧ vs (f c) = c.2 then A (js (f c)) (σ c).1 c.1 else 0) = 0 :=
        Finset.prod_eq_zero (mem_univ c₀) (ite_eq_right hc₀)
      rw [h0_lhs, AddMonoidAlgebra.coeff_zero, h0_rhs]
      split_ifs <;> rfl
  rw [sum_congr rfl fun f _ => hterm f]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := Function.Bijective) (univ.filter Function.Bijective) (fun _ => by simp)]

/-- Specialization of a nonzero contraction polynomial produces matrices `Z_j` with
`det(∑ j, A j ⊗ Z j) ≠ 0` (Section 9). -/
theorem full_substitution_of_contraction {t : ℕ} (A : Fin l → Matrix (Fin h) (Fin h) ℂ)
    (js : Fin (h * t) → Fin l) (us vs : Fin (h * t) → Fin t)
    (hne : (contractionDetPoly A js us vs).coeff (∑ s : Fin (h * t), Finsupp.single s 1) ≠ 0) :
    ∃ Z : Fin l → Matrix (Fin t) (Fin t) ℂ, (blowup A Z).det ≠ 0 := by
  have hP_ne : contractionDetPoly A js us vs ≠ 0 := fun h0 => by
    rw [h0, AddMonoidAlgebra.coeff_zero] at hne; exact hne rfl
  have hex : ∃ y : Fin (h * t) → ℂ, eval y (contractionDetPoly A js us vs) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hP_ne (MvPolynomial.funext fun y => by rw [hall y, map_zero])
  obtain ⟨y, hy⟩ := hex
  let Z (j : Fin l) : Matrix (Fin t) (Fin t) ℂ :=
    Matrix.of fun a b => ∑ s : Fin (h * t), if js s = j ∧ us s = a ∧ vs s = b then y s else 0
  refine ⟨Z, ?_⟩
  have heq : blowup A Z = (Matrix.of fun (r c : Fin h × Fin t) =>
      ∑ s : Fin (h * t), if us s = r.2 ∧ vs s = c.2 then C (A (js s) r.1 c.1) * X s else 0).map (eval y) := by
    ext ⟨i, a⟩ ⟨k, b⟩
    simp only [blowup, Z, Matrix.sum_apply, kronecker_apply, of_apply, Matrix.map_apply,
      map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (js s)]
    · by_cases h : us s = a ∧ vs s = b
      · simp [h]
      · simp [h]
    · intro j _ hj; simp [hj.symm]
    · intro hm; exact (hm (mem_univ _)).elim
  rw [heq]
  unfold contractionDetPoly at hy
  rw [RingHom.map_det] at hy
  exact hy

end HallAndContraction

end SecantCubic
