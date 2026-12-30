module
public import StrongListColoring.Invariance

/-! Pure tensors, product functionals and even-block interchange. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open MvPolynomial Finset Equiv
open scoped Classical
variable {K V W : Type*} [Field K]

def purePair (f : MvPolynomial V K) (g : MvPolynomial W K) : MvPolynomial (V ⊕ W) K :=
  rename Sum.inl f * rename Sum.inr g

theorem pure_mono (i : V →₀ ℕ) (j : W →₀ ℕ) (a b : K) :
    purePair (monomial i a) (monomial j b) = monomial (i.sumElim j) (a*b) := by
  rw [purePair, rename_monomial, rename_monomial, monomial_mul_monomial, Finsupp.sumElim_eq_add]

theorem pure_shift (c : K) (f : MvPolynomial V K) (g : MvPolynomial W K) :
    shift c (purePair f g) = purePair (shift c f) (shift c g) := by
  rw [purePair, map_mul, shift_rename, shift_rename, purePair]

theorem Bounded.pair {d : V → ℕ} {e : W → ℕ} {f : MvPolynomial V K} {g : MvPolynomial W K}
    (hf : Bounded d f) (hg : Bounded e g) : Bounded (Sum.elim d e) (purePair f g) := by
  rw [f.as_sum, g.as_sum, purePair, map_sum, map_sum, sum_mul]
  apply bounded_sum
  intro i hi
  rw [mul_sum]
  apply bounded_sum
  intro j hj
  rw [rename_monomial, rename_monomial, monomial_mul_monomial, ← Finsupp.sumElim_eq_add]
  apply bounded_mono
  rintro (v | w)
  · simpa using (bounded_iff ..).mp hf _ hi v
  · simpa using (bounded_iff ..).mp hg _ hj w

abbrev ConstantBound (m : ℕ) (f : MvPolynomial V K) := Bounded (fun _ => m) f

def Invariant (m : ℕ) (A : MvPolynomial V K →ₗ[K] K) :=
  ∀ f, ConstantBound m f → A (shift 1 f) = A f

def box (A : MvPolynomial V K →ₗ[K] K) (B : MvPolynomial W K →ₗ[K] K) :
    MvPolynomial (V ⊕ W) K →+ K where
  toFun f := f.coeff.sum fun i a =>
    A (monomial (i.comapDomain Sum.inl Sum.inl_injective.injOn) a) *
    B (monomial (i.comapDomain Sum.inr Sum.inr_injective.injOn) 1)
  map_zero' := by simp
  map_add' f g := by
    rw [AddMonoidAlgebra.coeff_add]
    apply Finsupp.sum_add_index' <;> simp [add_mul]

theorem box_pure (A : MvPolynomial V K →ₗ[K] K) (B : MvPolynomial W K →ₗ[K] K)
    (f : MvPolynomial V K) (g : MvPolynomial W K) :
    box A B (purePair f g) = A f * B g := by
  induction f using MvPolynomial.induction_on' with
  | add f f' h h' =>
    rw [show purePair (f+f') g = purePair f g + purePair f' g by simp [purePair,add_mul],
      map_add, h, h', map_add, add_mul]
  | monomial i a =>
    induction g using MvPolynomial.induction_on' with
    | add f g h h' =>
      rw [show purePair (monomial i a) (f+g) = purePair (monomial i a) f + purePair (monomial i a) g
          by simp [purePair,mul_add], map_add, h, h', map_add, mul_add]
    | monomial j b =>
      rw [pure_mono]
      change (Finsupp.single (i.sumElim j) (a*b)).sum
        (fun m c => A (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) c) *
        B (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) 1)) = _
      rw [Finsupp.sum_single_index (by simp), Finsupp.comapDomain_inl_sumElim,
        Finsupp.comapDomain_inr_sumElim]
      have he : monomial i (a*b) = b • monomial i a := by
        rw [← C_mul', C_mul_monomial, mul_comm]
      have hg : monomial j b = b • monomial j (1 : K) := by rw [← C_mul', C_mul_monomial, mul_one]
      rw [he,hg,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      ring

theorem box_shift {m : ℕ} {A : MvPolynomial V K →ₗ[K] K} {B : MvPolynomial W K →ₗ[K] K}
    (ha : Invariant m A) (hb : Invariant m B)
    {f : MvPolynomial (V ⊕ W) K} (hf : ConstantBound m f) :
    box A B (shift 1 f) = box A B f := by
  rw [f.as_sum, map_sum, map_sum, map_sum]
  apply sum_congr rfl
  intro i hi
  let a := i.comapDomain Sum.inl Sum.inl_injective.injOn
  let b := i.comapDomain Sum.inr Sum.inr_injective.injOn
  have he : monomial i (f.coeff i) = purePair (monomial a (f.coeff i)) (monomial b (1 : K)) := by
    rw [pure_mono, mul_one]; simp [a,b]
  have h := (bounded_iff ..).mp hf i hi
  rw [he,pure_shift,box_pure,box_pure,
    ha _ (bounded_mono _ _ _ (fun x => by simpa [a] using h (.inl x))),
    hb _ (bounded_mono _ _ _ (fun x => by simpa [b] using h (.inr x)))]

variable {p : ℕ} [Fact p.Prime] [Fintype V] [DecidableEq V]

theorem sign_difference {f : MvPolynomial V (ZMod p)}
    (hf : ConstantBound (p-2) f) (hi : shift 1 f = f) (σ : Perm V) :
    Difference (fun _ => p-2) (C (sgn (ZMod p) σ) * rename σ f - f) := by
  induction σ using Perm.swap_induction_on with
  | one =>
    rw [show (⇑(1 : Perm V)) = id by rfl, rename_id_apply]
    exact ⟨0,fun _ => by simp,by simp [sgn]⟩
  | swap_mul σ u v huv ih =>
    have hp := (Fact.out : p.Prime).two_le
    have hs := swap_difference huv (d := fun _ => p-2) (by intro; omega) rfl rfl
      (hf.permute σ (fun _ => rfl)) (by rw [shift_rename,hi])
    have hh := ih.sub (hs.scale (sgn (ZMod p) σ))
    rw [Perm.coe_mul, ← rename_rename, sgn_mul,
        show sgn (ZMod p) (swap u v) = -1 by simp [sgn, Perm.sign_swap huv], neg_one_mul, map_neg]
    convert hh using 1
    ring

theorem even_swap_sign :
    sgn K (Equiv.sumComm (V ⊕ V) (V ⊕ V)) = 1 := by
  let σ : Perm (V ⊕ V) := Equiv.sumComm V V
  have he := Perm.sign_eq_sign_of_equiv (Equiv.sumComm (V ⊕ V) (V ⊕ V))
    (σ.sumCongr σ) (Equiv.sumSumSumComm V V V V)
    (by rintro ((x | x) | (x | x)) <;> rfl)
  unfold sgn
  rw [he, Perm.sign_sumCongr, Units.val_mul, Int.cast_mul]
  exact sgn_sq σ

omit [DecidableEq V] in
theorem interchange {A B : MvPolynomial (V ⊕ V) (ZMod p) →ₗ[ZMod p] ZMod p}
    (ha : Invariant (p-2) A) (hb : Invariant (p-2) B)
    {f g : MvPolynomial (V ⊕ V) (ZMod p)}
    (hf : ConstantBound (p-2) f) (hg : ConstantBound (p-2) g)
    (hi : shift 1 f = f) (hj : shift 1 g = g) : A f * B g = A g * B f := by
  have hh : ConstantBound (p-2) (purePair f g) := by
    intro x; cases x <;> exact hf.pair hg _
  have hs := sign_difference hh (by rw [pure_shift, hi,hj]) (Equiv.sumComm (V ⊕ V) (V ⊕ V))
  have he : rename (Equiv.sumComm (V ⊕ V) (V ⊕ V)) (purePair f g) = purePair g f := by
    rw [purePair, map_mul, rename_rename, rename_rename, mul_comm]; rfl
  rw [he, even_swap_sign, map_one, one_mul] at hs
  obtain ⟨q,hq,h⟩ := hs
  have hq' := congrArg (box A B) h
  rw [map_sub,map_sub,box_shift ha hb hq,sub_self,box_pure,box_pure] at hq'
  exact (sub_eq_zero.mp hq'.symm).symm

end StrongListColoring
