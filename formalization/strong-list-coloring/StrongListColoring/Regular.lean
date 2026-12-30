module
public import StrongListColoring.Contraction

/-! Regular double copies and nonvanishing of their projection. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open MvPolynomial Finset
open scoped Classical
variable {K V W I : Type*} [Field K]

theorem BracketProduct.mul {d e : V → ℕ} {f g : MvPolynomial V K}
    (hf : BracketProduct d f) (hg : BracketProduct e g) : BracketProduct (d+e) (f*g) := by
  induction hf with
  | empty => simpa
  | @edge d f i j hij _ ih =>
    rw [mul_assoc, show raise i j d + e = raise i j (d+e) by
      ext x; simp only [Pi.add_apply, raise,bump]; omega]
    exact .edge hij ih

theorem BracketProduct.left {d : V → ℕ} {f : MvPolynomial V K}
    (hf : BracketProduct d f) :
    BracketProduct (Sum.elim d (0 : W → ℕ)) (rename Sum.inl f) := by
  induction hf with
  | empty =>
    rw [map_one, show Sum.elim (0 : V → ℕ) (0 : W → ℕ) = 0 by ext (x|x) <;> rfl]
    exact .empty
  | @edge d f i j hij _ ih =>
    rw [map_mul, D, map_sub, rename_X, rename_X, show Sum.elim (raise i j d) (0 : W → ℕ) =
      raise (.inl i) (.inl j) (Sum.elim d 0) by ext (x|x) <;> simp [raise,bump]]
    exact .edge (Sum.inl_injective.ne_iff.mpr hij) ih

theorem BracketProduct.right {d : V → ℕ} {f : MvPolynomial V K}
    (hf : BracketProduct d f) :
    BracketProduct (Sum.elim (0 : W → ℕ) d) (rename Sum.inr f) := by
  induction hf with
  | empty =>
    rw [map_one, show Sum.elim (0 : W → ℕ) (0 : V → ℕ) = 0 by ext (x|x) <;> rfl]
    exact .empty
  | @edge d f i j hij _ ih =>
    rw [map_mul, D, map_sub, rename_X, rename_X, show Sum.elim (0 : W → ℕ) (raise i j d) =
      raise (.inr i) (.inr j) (Sum.elim 0 d) by ext (x|x) <;> simp [raise,bump]]
    exact .edge (Sum.inr_injective.ne_iff.mpr hij) ih

theorem multi_word (L : List (V × V)) (h : ∀ e ∈ L, e.1 ≠ e.2) :
    BracketProduct (multidegree L) (multiPoly K L) := by
  induction L with
  | nil => exact .empty
  | cons e L ih =>
    rcases e with ⟨i,j⟩
    exact .edge (h _ (List.mem_cons_self ..)) (ih fun e he => h e (List.mem_cons_of_mem _ he))

theorem graph_word (s : Finset I) (F : I → V × V) (h : ∀ i ∈ s, (F i).1 ≠ (F i).2) :
    BracketProduct (degrees s F) (graphPoly K s F) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show degrees ∅ F = 0 by ext; simp [degrees, outDeg, inDeg, counts],graphPoly,prod_empty]
    exact .empty
  | @insert i s hi ih =>
    rw [degrees_insert s F hi,graphPoly,prod_insert hi]
    exact .edge (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

variable [Fintype V] {p : ℕ} [Fact p.Prime]

theorem P_word (G : SimpleGraph V) :
    BracketProduct (fun v => G.degree v) (P K G) := by
  rw [← graph_degrees]
  exact graph_word _ _ fun _ he => (edge_adj G he).ne

theorem projection_pure (hp : 2 < p) {f g : MvPolynomial V (ZMod p)}
    (hf : ConstantBound (p-2) f) (hg : ConstantBound (p-2) g) :
    π p V (purePair f g) = pairing (fun _ => p-2) f g := by
  have he := wilson_split (p := p) (p-2) 1 (by omega)
  have he' : ((p-2).factorial : ZMod p) = 1 := by simpa using he
  simpa [he'] using projection_vertical hp (fun _ => p-2) 0 (by simp) hf hg

theorem projection_local (hp : 2 < p) {i j : ℕ} (hi : i ≤ p-2) (hj : j ≤ p-2) :
    π p Unit (purePair (monomial (Finsupp.single () i) 1)
      (monomial (Finsupp.single () j) 1)) = if i+j = p-2 then 1 / (i+1 : ZMod p) else 0 := by
  rw [projection_pure hp (bounded_mono _ _ _ (by rintro ⟨⟩; simpa using hi))
    (bounded_mono _ _ _ (by rintro ⟨⟩; simpa using hj)),pairing_mono]
  simp [binary_eq, weight_prime hp hi]

def Γ (G : SimpleGraph V) (p : ℕ) [Fact p.Prime] (R : List (V × V)) :=
  E (ZMod p) (fun v => p-2-G.degree v) * purePair (P (ZMod p) G) (multiPoly (ZMod p) R)

/-- An actual regular double-copy word, with the original and the dual on opposite copies. -/
theorem regularDoubleCopy (G : SimpleGraph V) (hp : 2 < p) (h : Ore G p) :
    ∃ R : List (V × V), (∀ e ∈ R, e.1 ≠ e.2) ∧ (∀ v, multidegree R v = G.degree v) ∧
      BracketProduct (fun _ => p-2) (Γ G p R) ∧ π p V (Γ G p R) ≠ 0 := by
  obtain ⟨R,hR,hd,hc⟩ := dualMultigraph G h
  let d := fun v => G.degree v
  let k := fun v => p-2-d v
  have hf := P_word (K := ZMod p) G
  have hg := multi_word (K := ZMod p) R hR
  rw [show multidegree R = d from funext hd] at hg
  have he (v) : k v + d v = p-2 := Nat.sub_add_cancel (h.degree v)
  refine ⟨R,hR,hd,?_,?_⟩
  · have hh := (E_word (K := ZMod p) k).mul (hf.left.mul hg.right)
    have hdeg : dup k + (Sum.elim d (0 : V → ℕ) + Sum.elim (0 : V → ℕ) d) = fun _ => p-2 := by
      ext (v | v) <;> simp [dup,he]
    change BracketProduct (dup k + (Sum.elim d (0 : V → ℕ) + Sum.elim (0 : V → ℕ) d))
      (Γ G p R) at hh
    rwa [hdeg] at hh
  · rw [Γ,projection_vertical hp d k he hf.span.bounded hg.span.bounded]
    refine mul_ne_zero (prod_ne_zero_iff.mpr ?_) hc
    intro i _
    have := he i
    exact mul_ne_zero (factorial_ne_zero _ (by omega)) (factorial_ne_zero _ (by omega))

end StrongListColoring
