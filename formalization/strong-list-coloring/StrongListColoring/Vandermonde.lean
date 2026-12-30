module
public import StrongListColoring.Regular
public import Mathlib.Data.Fin.Rev

/-! The central coefficient for any arrangement of full clique blocks. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open MvPolynomial Finset Equiv
open scoped Classical
variable {K B W V : Type*} [Field K] [Fintype B] [Fintype W] {n p : ℕ}

def center (W : Type*) [Fintype W] (m : ℕ) : W →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => m)

@[simp] theorem center_apply (m : ℕ) (i : W) : center W m i = m := rfl

def arrangement (e : B × Fin n ≃ W) (σ : GroupBlock B n) : W →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (σ (e.symm i).1 (e.symm i).2).val)

omit [Fintype B] in
@[simp] theorem arrangement_apply (e : B × Fin n ≃ W) (σ : GroupBlock B n) (b : B) (i : Fin n) :
    arrangement e σ (e (b,i)) = (σ b i).val := by
  change (σ (e.symm _).1 (e.symm _).2).val = _
  rw [e.symm_apply_apply]

omit [Fintype B] in
theorem arrangement_injective (e : B × Fin n ≃ W) : Function.Injective (arrangement e) := by
  intro σ τ h
  funext b
  apply Equiv.ext
  intro i
  apply Fin.ext
  rw [← arrangement_apply e σ b i, ← arrangement_apply e τ b i, h]

def H (K : Type*) [Field K] (e : B × Fin n ≃ W) : MvPolynomial W K :=
  ∏ b : B, ∏ i : Fin n, ∏ j ∈ Ioi i, D K (e (b,j)) (e (b,i))

theorem H_expansion (e : B × Fin n ≃ W) :
    H K e = ∑ σ : GroupBlock B n, C (signBlock K σ) * monomial (arrangement e σ) 1 := by
  let Xb (b : B) (i : Fin n) := (X (e (b,i)) : MvPolynomial W K)
  have he (b : B) : (∏ i : Fin n, ∏ j ∈ Ioi i, (Xb b j - Xb b i)) =
      ∑ σ : Perm (Fin n), C (sgn K σ) * ∏ i : Fin n, Xb b i ^ (σ i).val := by
    rw [← Matrix.det_vandermonde, ← Matrix.det_transpose, Matrix.det_apply']
    simp [Matrix.vandermonde_apply, sgn]
  change (∏ b, ∏ i, ∏ j ∈ Ioi i, (Xb b j - Xb b i)) = _
  simp_rw [he]
  rw [Fintype.prod_sum (fun b (σ : Perm (Fin n)) =>
      C (sgn K σ) * ∏ i : Fin n, Xb b i ^ (σ i).val)]
  apply sum_congr rfl
  intro σ _
  rw [prod_mul_distrib, ← map_prod, signBlock]
  congr 1
  have ha : arrangement e σ =
      ∑ b, ∑ i, Finsupp.single (e (b,i)) (σ b i).val := by
    ext x
    obtain ⟨⟨b,i⟩,rfl⟩ := e.surjective x
    simp [Finsupp.single_apply,ite_and]
  rw [ha,monomial_sum_one]
  simp_rw [monomial_sum_one, ← X_pow_eq_monomial]
  rfl

theorem H_coeff (e : B × Fin n ≃ W) (σ : GroupBlock B n) :
    (H K e).coeff (arrangement e σ) = signBlock K σ := by
  rw [H_expansion, coeff_sum]
  simp [coeff_C_mul,coeff_monomial,(arrangement_injective e).eq_iff]

theorem H_bounded (e : B × Fin n ≃ W) : ConstantBound (n-1) (H K e) := by
  rw [H_expansion]
  apply bounded_sum
  intro σ _
  apply Bounded.const_mul
  apply bounded_mono
  intro x
  obtain ⟨⟨b,i⟩, rfl⟩ := e.surjective x
  rw [arrangement_apply]
  exact Nat.le_pred_of_lt (σ b i).isLt

omit [Fintype W] in
theorem H_fixed (e : B × Fin n ≃ W) (c : K) : shift c (H K e) = H K e := by
  simp [H]

def reverseBlock (B : Type*) (n : ℕ) : GroupBlock B n := fun _ => Fin.revPerm

omit [Fintype B] in
theorem arrangement_complement (e : B × Fin n ≃ W) (σ : GroupBlock B n) :
    center W (n-1) = arrangement e (reverseBlock B n * σ) + arrangement e σ := by
  ext x
  obtain ⟨⟨b,i⟩,rfl⟩ := e.surjective x
  rw [center_apply,add_apply,arrangement_apply,arrangement_apply]
  change n-1 = (σ b i).rev.val + (σ b i).val
  rw [Fin.val_rev]
  omega

theorem H_square (e : B × Fin n ≃ W) :
    (H K e * H K e).coeff (center W (n-1)) =
      (Fintype.card (GroupBlock B n) : K) * signBlock K (reverseBlock B n) := by
  nth_rw 2 [H_expansion]
  rw [mul_sum, coeff_sum]
  have h (σ : GroupBlock B n) :
      (H K e * (C (signBlock K σ) * monomial (arrangement e σ) 1)).coeff (center W (n-1)) =
        signBlock K (reverseBlock B n) := by
    rw [arrangement_complement e σ, mul_left_comm, coeff_C_mul, coeff_mul_monomial,
      H_coeff,signBlock_mul,mul_one,mul_left_comm,signBlock_sq,mul_one]
  simp_rw [h,sum_const,card_univ,nsmul_eq_mul]

theorem contract_sum {I : Type*} (d : W → ℕ) (f : MvPolynomial W K) (s : Finset I)
    (g : I → MvPolynomial W K) :
    contract d f (∑ i ∈ s, g i) = ∑ i ∈ s, contract d f (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [contract_zero]
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, contract_add, ih]

theorem contract_center (m : ℕ) (f : MvPolynomial W K) (j : W →₀ ℕ) :
    contract (fun _ => m) f (monomial j 1) =
      (∏ x, raw K m (m-j x) (j x)) * (f * monomial j 1).coeff (center W m) := by
  induction f using MvPolynomial.induction_on' with
  | add f g h g' => simp [contract_add_left, h, g', add_mul, mul_add]
  | monomial i a =>
    rw [contract_mono, monomial_mul_monomial, coeff_monomial, mul_one]
    by_cases h : center W m = i+j
    · have he (x : W) : m-j x = i x := by
        have hx := congrArg (fun q : W →₀ ℕ => q x) h
        change m = i x + j x at hx
        omega
      simp only [ite_eq_left h, he, kernel]
      exact mul_comm _ _
    · rw [ite_eq_right h, mul_zero, kernel]
      have h' : ∃ x, i x + j x ≠ m := by
        by_contra! hh
        exact h (Finsupp.ext fun x => (hh x).symm)
      obtain ⟨x,hx⟩ := h'
      rw [prod_eq_zero (mem_univ x) (by simp [raw,hx]), mul_zero]

variable [Fact p.Prime]

def blockWeight (p : ℕ) [Fact p.Prime] : ZMod p :=
  ∏ i : Fin (p-1), weight (ZMod p) (p-2) i.val

theorem blockWeight_ne (hp : 2 < p) : blockWeight p ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  rw [weight_prime hp (by omega)]
  have he := cast_pos_ne_zero (show 0 < i.val+1 by omega) (show i.val+1 < p by omega)
  push_cast at he
  exact div_ne_zero one_ne_zero he

theorem arrangement_weight (hp : 2 < p) (e : B × Fin (p-1) ≃ W) (σ : GroupBlock B (p-1)) :
    (∏ x, raw (ZMod p) (p-2) (p-2-arrangement e σ x) (arrangement e σ x)) =
      blockWeight p ^ Fintype.card B := by
  have he := wilson_split (p := p) (p-2) 1 (by omega)
  have he' : ((p-2).factorial : ZMod p) = 1 := by simpa using he
  rw [← e.prod_comp, Fintype.prod_prod_type, ← card_univ, ← prod_const]
  apply prod_congr rfl
  intro b _
  unfold blockWeight
  apply Fintype.prod_equiv ((σ b).trans Fin.revPerm)
  intro i
  rw [arrangement_apply]
  change _ = weight _ _ (σ b i).rev.val
  have hi := (σ b i).isLt
  have hrev : (σ b i).rev.val = p-2-(σ b i).val := by rw [Fin.val_rev]; omega
  rw [hrev,weight,he',div_one,raw,ite_eq_left (by omega),show p-2-(p-2-(σ b i).val) =
    (σ b i).val by omega]

theorem H_pair (hp : 2 < p) (e : B × Fin (p-1) ≃ W) (f : MvPolynomial W (ZMod p)) :
    pairing (fun _ => p-2) f (H (ZMod p) e) =
      blockWeight p ^ Fintype.card B * (f * H (ZMod p) e).coeff (center W (p-2)) := by
  rw [pairing,norm_prime,div_one,H_expansion,contract_sum,mul_sum,coeff_sum,mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [contract_scale,contract_center,arrangement_weight hp,mul_left_comm f,coeff_C_mul,mul_left_comm]


variable [Fintype V]

/-- Every clique factor has nonzero projection, independently of its placement. -/
theorem projection_cliques (hp : 2 < p) (e : B × Fin (p-1) ≃ V ⊕ V) :
    π p V (H (ZMod p) e) ≠ 0 := by
  have hb : ConstantBound (p-2) (H (ZMod p) e) := H_bounded e
  have hi := H_fixed e (1 : ZMod p)
  have he := pairing_factorization hb hi hb hi
  rw [H_pair hp, show p-2 = p-1-1 by omega, H_square] at he
  have hc : (Fintype.card (GroupBlock B (p-1)) : ZMod p) ≠ 0 := by
    simp only [GroupBlock,Fintype.card_fun,Fintype.card_perm,Fintype.card_fin,Nat.cast_pow]
    exact pow_ne_zero _ (factorial_ne_zero _ (by omega))
  have hs : signBlock (ZMod p) (reverseBlock B (p-1)) ≠ 0 := by
    intro hz
    have := signBlock_sq (K := ZMod p) (reverseBlock B (p-1))
    simp [hz] at this
  intro hz
  rw [hz,mul_zero] at he
  exact mul_ne_zero (pow_ne_zero _ (blockWeight_ne hp)) (mul_ne_zero hc hs) he

/-- Equation (5) with the block normalization written as division. -/
theorem clique_factorization (hp : 2 < p) (e : B × Fin (p-1) ≃ V ⊕ V)
    {f : MvPolynomial (V ⊕ V) (ZMod p)} (hf : ConstantBound (p-2) f) (hi : shift 1 f = f) :
    (f * H (ZMod p) e).coeff (center _ (p-2)) =
      ((-1 : ZMod p)^Fintype.card V * π p V f * π p V (H (ZMod p) e)) /
      (blockWeight p ^ Fintype.card B) := by
  rw [eq_div_iff (pow_ne_zero _ (blockWeight_ne hp)), mul_comm, ← H_pair hp]
  exact pairing_factorization hf hi (H_bounded e) (H_fixed e _)

/-- The regular double copy works against every full clique factor on its vertices. -/
theorem doubleCopyCentral (G : SimpleGraph V) (hp : 2 < p) (h : Ore G p)
    (e : B × Fin (p-1) ≃ V ⊕ V) :
    ∃ R : List (V × V), (∀ a ∈ R, a.1 ≠ a.2) ∧ (∀ v, multidegree R v = G.degree v) ∧
      BracketProduct (fun _ => p-2) (Γ G p R) ∧ π p V (Γ G p R) ≠ 0 ∧
      (Γ G p R * H (ZMod p) e).coeff (center _ (p-2)) ≠ 0 := by
  obtain ⟨R,hR,hd,hΓ,hπ⟩ := regularDoubleCopy G hp h
  refine ⟨R,hR,hd,hΓ,hπ,?_⟩
  rw [clique_factorization hp e hΓ.span.bounded (hΓ.fixed 1)]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) hπ)
    (projection_cliques hp e)) (pow_ne_zero _ (blockWeight_ne hp))

end StrongListColoring
