import SecantCubic.CubicPure

noncomputable section

namespace SecantCubic

open Finset Equiv MvPolynomial SecantDegree
open scoped Classical ComplexConjugate

section WordsAndForms

variable {κ : CubicFormat} {D : κ.Color → ℕ} {T : Type}

private theorem splitRestriction {X : Type} [Fintype X] (S : X → Prop)
    (p : Perm X) (hp : ∀ x, S x ↔ S (p x)) :
    ∃ q : Perm X, (∀ x, S x → q x = x) ∧ (∀ x, ¬S x → q x = p x) := by
  let f := fun x => if S x then x else p x
  have hi : Function.Injective f := by
    intro x y he
    by_cases hx : S x <;> by_cases hy : S y <;> simp [f, hx, hy] at he
    · exact he
    · exact (hy ((hp y).mpr (he ▸ hx))).elim
    · exact (hx ((hp x).mpr (he.symm ▸ hy))).elim
    · exact he
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, rfl⟩),
    fun _ h => ite_eq_left h, fun _ h => ite_eq_right h⟩

private theorem commuteChain {V : Type} [DecidableEq T]
    (P : Finset T → V → V) (Q : List (Finset T) → V → V)
    (hnil : ∀ x, Q [] x = x) (hcons : ∀ S L x, Q (S :: L) x = Q L (P S x))
    (hdisj : ∀ {S U}, Disjoint S U → ∀ x, P S (P U x) = P U (P S x))
    {A : Finset T} {L : List (Finset T)} (hc : CubicCover A L) :
    ∀ U, Disjoint U A → ∀ h, Q L (P U h) = P U (Q L h) := by
  induction hc with
  | nil => intros; simp only [hnil]
  | @cons S A' L' hSA _ _ ih =>
    intro U hUA h
    rw [hcons, hcons, hdisj (disjoint_of_subset_right hSA hUA).symm,
      ih U (disjoint_of_subset_right sdiff_subset hUA)]
private theorem hcomm [DecidableEq T] {A' : Finset T} {L' : List (Finset T)} (hc : CubicCover A' L') :
      ∀ U : Finset T, Disjoint U A' → ∀ h : CubicForm κ D T,
        cubicProjections L' (cubicProject U h) = cubicProject U (cubicProjections L' h) := by
  exact commuteChain cubicProject cubicProjections (fun _ => rfl) (fun _ _ _ => rfl)
    (fun h => cubicProject_commute h) hc

private theorem hidem [DecidableEq T] {A' : Finset T} {L' : List (Finset T)} (hc : CubicCover A' L') :
      ∀ h : CubicForm κ D T, cubicProjections L' (cubicProjections L' h) = cubicProjections L' h := by
  induction hc with
  | nil => intro h; rfl
  | @cons S A' L' hSA _ hc' ih =>
    intro h
    have hdisj : Disjoint S (A' \ S) := disjoint_sdiff_self_right
    change cubicProjections L' (cubicProject S (cubicProjections L' (cubicProject S h))) =
      cubicProjections L' (cubicProject S h)
    rw [← hcomm hc' S hdisj, cubicProject_idem, ih]

private theorem hsa [Fintype T] [DecidableEq T] {A' : Finset T} {L' : List (Finset T)} (hc : CubicCover A' L') :
      ∀ h₁ h₂ : CubicForm κ D T, dot (cubicProjections L' h₁) h₂ = dot h₁ (cubicProjections L' h₂) := by
  induction hc with
  | nil => intros; rfl
  | @cons S A' L' hSA _ hc' ih =>
    intro h₁ h₂
    have hdisj : Disjoint S (A' \ S) := disjoint_sdiff_self_right
    change dot (cubicProjections L' (cubicProject S h₁)) h₂ =
      dot h₁ (cubicProjections L' (cubicProject S h₂))
    rw [ih, cubicProject_selfAdjoint, ← hcomm hc' S hdisj]

private theorem hlabel [Fintype T] [DecidableEq T] {A' : Finset T} {L' : List (Finset T)} (hc : CubicCover A' L') :
      ∃ l : T → ℕ, (∀ t ∈ A', l t < L'.length) ∧
        ∀ π : (c : κ.Color) → Perm (T × Fin (κ.mult c)),
          (∀ c t j, t ∉ A' → π c (t, j) = (t, j)) →
          (∀ c t j, l (π c (t, j)).1 = l t) →
          ∀ (h : CubicForm κ D T) (w : CubicWord κ D T),
            cubicProjections L' h (moveCubicWord π w) = cubicProjections L' h w := by
  induction hc with
  | nil =>
    refine ⟨fun _ => 0, fun _ ht => (notMem_empty _ ht).elim, fun π hfix _ h w => ?_⟩
    have h1 : moveCubicWord π w = w := by
      funext c ⟨t, j⟩
      exact congrArg (w c) (hfix c t j (notMem_empty t))
    rw [h1]
  | @cons S A' L' hSA hSne hc' ih =>
    obtain ⟨l', hl', hinv'⟩ := ih
    let l : T → ℕ := fun t => if t ∈ S then 0 else l' t + 1
    refine ⟨l, fun t ht => ?_, fun π hfix hpres h w => ?_⟩
    · by_cases htS : t ∈ S
      · simp [l, htS]
      · have htd : t ∈ A' \ S := mem_sdiff.mpr ⟨ht, htS⟩
        simp only [l, htS, ite_false, List.length_cons]
        exact Nat.succ_lt_succ (hl' t htd)
    · -- Split `π` into the part on `S` and the part on `A' \ S`!
      have hS_closed : ∀ c t j, t ∈ S ↔ (π c (t, j)).1 ∈ S := by
        intro c t j
        have hp := hpres c t j
        by_cases h1 : t ∈ S <;> by_cases h2 : (π c (t, j)).1 ∈ S <;>
          simp [l, h1, h2] at hp ⊢

      choose q hq hq' using fun c => splitRestriction
        (fun p : T × Fin (κ.mult c) => p.1 ∈ S) (π c)
        (fun p => hS_closed c p.1 p.2)
      let r : (c : κ.Color) → Perm (T × Fin (κ.mult c)) := fun c => (q c)⁻¹ * π c
      have hr : ∀ c t j, t ∉ S → r c (t, j) = (t, j) := by
        intro c t j ht
        change (q c)⁻¹ (π c (t, j)) = _
        rw [← hq' c (t,j) ht, Perm.inv_eq_iff_eq]
      have hsplit : moveCubicWord π w = moveCubicWord r (moveCubicWord q w) := by
        rw [moveCubicWord_mul]
        simp [r]
      rw [hsplit]
      change cubicProjections L' (cubicProject S h) _ = _
      have hdisj : Disjoint S (A' \ S) := disjoint_sdiff_self_right
      rw [hcomm hc' S hdisj, cubicProject_sym _ _ _ hr, ← hcomm hc' S hdisj]
      apply hinv' q
      · intro c t j htd
        by_cases ht : t ∈ S
        · exact hq c _ ht
        · rw [hq' c _ ht, hfix c t j (fun h => htd (mem_sdiff.mpr ⟨h, ht⟩))]
      · intro c t j
        by_cases ht : t ∈ S
        · rw [hq c _ ht]
        · rw [hq' c _ ht]
          simpa [l, ← hS_closed c t j, ht] using hpres c t j

/-- Certificate extracted from a nonzero `cubicProjections L f` on a disjoint cover `L` of `A`. -/
theorem CubicCover.certificate [Fintype T] [DecidableEq T] {A : Finset T} {L : List (Finset T)}
    (c : CubicCover A L) {f : CubicForm κ D T} (hn : cubicProjections L f ≠ 0) :
    ∃ (l : T → ℕ), (∀ t ∈ A, l t < L.length) ∧
      ∃ g : CubicForm κ D T,
        (∀ π : (c : κ.Color) → Perm (T × Fin (κ.mult c)),
          (∀ c t j, t ∉ A → π c (t, j) = (t, j)) →
          (∀ c t j, l (π c (t, j)).1 = l t) → ∀ w, g (moveCubicWord π w) = g w) ∧
        dot g f ≠ 0 := by
  obtain ⟨l, hl, hinv⟩ := hlabel (D := D) c
  refine ⟨l, hl, cubicProjections L f, fun π hfix hpres w => hinv π hfix hpres f w, ?_⟩
  have he : dot (cubicProjections L f) f = dot (cubicProjections L f) (cubicProjections L f) := by
    conv_rhs => rw [← hsa c, hidem c]
  rw [he]
  intro h0
  have hpos := energy_pos hn
  rw [energy, h0, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

end WordsAndForms

end SecantCubic
