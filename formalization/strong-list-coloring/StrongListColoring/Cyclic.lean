module
public import StrongListColoring.Moments

/-! The concrete cyclic basis of the two-slot space. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open MvPolynomial Finset
open scoped Classical
variable {K V : Type*} [Field K]

theorem shift_add (a b : K) (f : MvPolynomial V K) :
    shift a (shift b f) = shift (a+b) f := by
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add _ _ h h' => simp [h,h']
  | mul_X _ _ h => simp [h,add_assoc]

theorem shift_zero (f : MvPolynomial V K) : shift 0 f = f := by
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add _ _ h h' => simp [h,h']
  | mul_X _ _ h => simp [h]

theorem shift_iterate (n : ℕ) (f : MvPolynomial V K) :
    (⇑(shift (1 : K)))^[n] f = shift (n : K) f := by
  induction n with
  | zero => simp [shift_zero]
  | succ n ih => rw [Function.iterate_succ_apply', ih, shift_add, Nat.cast_succ, add_comm]

variable {p : ℕ} [Fact p.Prime]

theorem shift_period (f : MvPolynomial V (ZMod p)) : (⇑(shift 1))^[p] f = f := by
  rw [shift_iterate,ZMod.natCast_self,shift_zero]

abbrev Two := Unit ⊕ Unit
abbrev OrbitIndex (p : ℕ) := Option (Fin (p-2) × ZMod p)

def twoSlot (p : ℕ) [Fact p.Prime] : Submodule (ZMod p) (MvPolynomial Two (ZMod p)) where
  carrier := {f | ConstantBound (p-2) f}
  zero_mem' := fun _ => by simp
  add_mem' := fun h g => Bounded.add h g
  smul_mem' c f hf := by
    rw [← C_mul']
    exact Bounded.const_mul hf c

def g (r : Fin (p-2)) (s : ZMod p) : MvPolynomial Two (ZMod p) :=
  (X (.inl ()) + C s)^(r.val+1) * (X (.inr ()) + C s)^(p-2)

theorem shift_g (r : Fin (p-2)) (s c : ZMod p) : shift c (g r s) = g r (c+s) := by
  simp [g, add_assoc]

theorem g_zero (r : Fin (p-2)) :
    g r 0 = purePair (monomial (Finsupp.single () (r.val+1)) (1 : ZMod p))
      (monomial (Finsupp.single () (p-2)) 1) := by
  rw [← X_pow_eq_monomial, ← X_pow_eq_monomial]
  simp [g,purePair]

theorem g_bounded (r : Fin (p-2)) (s : ZMod p) : ConstantBound (p-2) (g r s) := by
  have h₁ : ConstantBound (p-2) (monomial (Finsupp.single () (r.val+1)) (1 : ZMod p)) :=
    bounded_mono _ _ _ (by rintro ⟨⟩; simp)
  have h₂ : ConstantBound (p-2) (monomial (Finsupp.single () (p-2)) (1 : ZMod p)) :=
    bounded_mono _ _ _ (by rintro ⟨⟩; simp)
  have hh : ConstantBound (p-2) (g r (0 : ZMod p)) := by
    rw [g_zero]
    intro i; cases i <;> exact h₁.pair h₂ _
  simpa only [shift_g,add_zero] using hh.shift s

theorem g_orthogonal (hp : 2 < p) (r : Fin (p-2)) (s : ZMod p) :
    pairing (fun _ => p-2) (line p Unit) (g r s) = 0 := by
  have h := pairing_shift _ _ _ (line_word (p := p) (V := Unit)).span.bounded (g_bounded r 0) s
  rw [line_word.fixed,shift_g,add_zero] at h
  rw [h]
  have hπ : π p Unit (g r 0) = 0 := by
    rw [g_zero,projection_local hp (by omega) le_rfl,ite_eq_right (by omega)]
  rw [projection_formula] at hπ
  exact (mul_eq_zero.mp hπ).resolve_left (pow_ne_zero _ (by simp))

def cyclicFamily (p : ℕ) [Fact p.Prime] : OrbitIndex p → twoSlot p
  | none => ⟨line p Unit,line_word.span.bounded⟩
  | some (r,s) => ⟨g r s,g_bounded r s⟩

theorem line_two : line p Unit =
    (X (.inl ()) - X (.inr ()) : MvPolynomial Two (ZMod p)) ^ (p-2) := by
  simp [line,E,D]

theorem cyclicLinearIndependent :
    LinearIndependent (ZMod p) (cyclicFamily p) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have he := congrArg (twoSlot p).subtype ha
  have hs (x y : ZMod p) := congrArg (eval (Sum.elim (fun _ : Unit => x) (fun _ : Unit => y))) he
  have hxy (x y : ZMod p) :
      a none * (x-y)^(p-2) + (∑ r : Fin (p-2), ∑ s : ZMod p,
        a (some (r,s)) * ((x+s)^(r.val+1) * (y+s)^(p-2))) = 0 := by
    have hh := hs x y
    rw [Fintype.sum_option, Fintype.sum_prod_type] at hh
    simp only [map_add, map_sum, map_zero, map_smul, Submodule.subtype_apply, ← C_mul',
      map_mul,eval_C,cyclicFamily,line_two,g,map_pow,map_sub,eval_X,Sum.elim_inl,Sum.elim_inr] at hh
    exact hh
  obtain ⟨h₀,h₁⟩ := cyclic_independence (fun r s => a (some (r,s))) (a none) hxy
  rintro (_ | ⟨r,s⟩)
  · exact h₀
  · exact h₁ r s

def gridPoints (p : ℕ) [Fact p.Prime] := (univ : Finset (ZMod p)).erase 0

def gridMap (p : ℕ) [Fact p.Prime] :
    twoSlot p →ₗ[ZMod p] ((Two → ↥(gridPoints p)) → ZMod p) where
  toFun f x := eval (fun i => (x i).val) f.val
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp [← C_mul']

theorem gridMap_injective : Function.Injective (gridMap p) := by
  intro f g h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => gridPoints p)
  · intro i
    have hh := Bounded.sub (d := fun _ => p-2) (f := f.val) (g := g.val) f.property g.property i
    have := (Fact.out : p.Prime).two_le
    simp only [gridPoints,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
    exact hh.trans_lt (show p-2 < p-1 by omega)
  · intro x hx
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun h (fun i => ⟨x i, hx i⟩))

theorem cyclic_card :
    Fintype.card (OrbitIndex p) = Module.finrank (ZMod p) (twoSlot p) := by
  let _ := FiniteDimensional.of_injective (gridMap p) gridMap_injective
  apply le_antisymm (cyclicLinearIndependent (p := p)).fintype_card_le_finrank
  apply (LinearMap.finrank_le_finrank_of_injective (gridMap_injective (p := p))).trans
  rw [Module.finrank_fintype_fun_eq_card]
  simp [OrbitIndex,Two,gridPoints,ZMod.card]
  have := (Fact.out : p.Prime).two_le
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le this
  rw [hn]
  simp
  nlinarith

/-- The basis consists of e and the p translates of each of the p-2 monomials. -/
def cyclicBasis (p : ℕ) [Fact p.Prime] :
    Module.Basis (OrbitIndex p) (ZMod p) (twoSlot p) :=
  basisOfLinearIndependentOfCardEqFinrank cyclicLinearIndependent cyclic_card

@[simp] theorem cyclicBasis_apply (i : OrbitIndex p) :
    cyclicBasis p i = cyclicFamily p i := by
  rw [cyclicBasis,coe_basisOfLinearIndependentOfCardEqFinrank]

end StrongListColoring
