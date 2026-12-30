import SecantCubic.SlotTests

/-!
# The diagonal marginal from retained letter counts

Average the second position over all positions other than the first.
Adding back the first position only adds a square, so an upper bound
needs no estimate for collisions.
-/
noncomputable section
namespace SecantCubic.Cut.Slot
open Equiv Matrix Finset Filter Topology QuantumDeFinetti QuantumDeFinetti.Source
open scoped Classical

variable {α : Type} {N : ℕ}

def pairMean (A : Source α N) (f : Option α → ℝ) (a b : Fin N) :=
  ∑ i, ‖A.amp i‖^2 * (f (A.word i a) * f (A.word i b))

theorem move_second (A : Source α N) (f : Option α → ℝ) (a b c : Fin N)
    (hb : b ≠ a) (hc : c ≠ a) : pairMean A f a b = pairMean A f a c := by
  obtain ⟨e,hw,_,ha⟩ := A.symmetry (Equiv.swap c b)
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have he : ‖A.amp (e i)‖^2 = ‖A.amp i‖^2 := by
    simpa [Complex.mul_conj,Complex.sq_norm] using congrArg Complex.re (ha i i rfl)
  rw [he,hw,Function.comp_apply,Function.comp_apply,Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hc.symm hb.symm]

theorem pair_bound (A : Source α N) (f : Option α → ℝ) (a b : Fin N) (hb : b ≠ a)
    (hN : 2 ≤ N) {C : ℝ} (hf : ∀ s, |f s| ≤ C) :
    pairMean A f a b ≤ 2 * C *
      ∑ i, ‖A.amp i‖^2 * |(∑ t, f (A.word i t)) / N| := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hu : (N : ℝ) - 1 = ((univ.erase a).card : ℝ) := by
    rw [card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin,Nat.cast_sub (by omega),
      Nat.cast_one]
  apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ) - 1 by linarith)
  calc
    _ = ∑ t ∈ univ.erase a, pairMean A f a t := by
      rw [hu,← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun t ht => move_second A f a b t hb (mem_erase.mp ht).1
    _ ≤ ∑ t, pairMean A f a t := by
      apply sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      intro t ht hn
      have : t = a := by_contra fun h => hn (mem_erase.mpr ⟨h,ht⟩)
      subst t
      exact sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
    _ ≤ _ := by
      unfold pairMean
      rw [sum_comm]
      simp only [Finset.mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum,← Finset.mul_sum,abs_div,Nat.abs_cast]
      let y := ∑ t, f (A.word i t)
      calc
        _ ≤ ‖A.amp i‖^2 * (C * |y|) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact (le_abs_self _).trans (by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _))
        _ ≤ _ := by
          have hc := (abs_nonneg _).trans (hf none)
          have hp : (0 : ℝ) < N := by linarith
          change _ ≤ ((N : ℝ) - 1) * (2 * C * (‖A.amp i‖^2 * (|y| / N)))
          field_simp
          nlinarith [mul_nonneg (show 0 ≤ (N : ℝ) - 2 by linarith)
            (show 0 ≤ C * ‖A.amp i‖^2 * |y| by positivity)]

variable {κ : CubicFormat} {L : ℕ}

abbrev Locations (κ : CubicFormat) (L : ℕ) := Option (Index κ L × Index κ L)

def atRow (i : CubicLetter κ) : Locations κ L → Symbol κ
  | none => .inl i
  | some (e,k) => addr e i k

def allowed (i : CubicLetter κ) : Locations κ L → Prop
  | none => True
  | some (e,k) => ColorTriple κ e.val.1 i.1 k.val.1 ∧ i ≠ k.val

def contains (L : ℕ) (i : CubicLetter κ) (s : Option (Symbol κ)) : Prop :=
  ∃ p : Locations κ L, allowed i p ∧ s = some (atRow i p)

theorem atRow_inj (i : CubicLetter κ) :
    Function.Injective (atRow (L := L) i) := by
  rintro (_|⟨e,k⟩) (_|⟨d,l⟩) <;> simp [atRow,addr] <;>
    split_ifs <;> simp <;> grind

def rowSymbol (i : CubicLetter κ) (p : Option (Locations κ L)) := p.map (atRow i)

def rowWeight (i : CubicLetter κ) (a : ℝ) : Option (Locations κ L) → ℝ
  | none => -a
  | some p => if allowed i p then 1 else 0

theorem row_weight (a : CubicLetter κ → ℝ) (i : CubicLetter κ)
    (p : Option (Locations κ L)) :
    (rowTest a i i L).weight p = rowWeight i (a i) p := by
  rcases p with _|_|⟨e,k⟩
  · simp [rowTest,rowWeight]
  · simp [rowTest,rowWeight,allowed]
  have he : code i = code k.val ↔ i = k.val := Encodable.encode_injective.eq_iff
  simp only [rowTest,rowWeight,allowed,orient]
  split_ifs <;> simp_all
  grind

theorem row_response (a : ℝ) (i : CubicLetter κ) (s : Option (Symbol κ)) (L : ℕ) :
    response (rowSymbol (L := L) i) (rowWeight i a) s =
      (if contains L i s then 1 else 0) - a := by
  rw [response,Fintype.sum_option]
  simp only [rowWeight,rowSymbol,Option.map_none,Option.map_some,mark,mul_one]
  split
  · next h =>
    obtain ⟨p,hp,rfl⟩ := h
    rw [sum_eq_single_of_mem p (mem_univ _)]
    · simp [hp]; ring
    · intro k _ hn
      have hne : atRow i p ≠ atRow i k := fun h => hn (atRow_inj i h).symm
      simp [hne]
  · next h =>
    rw [sum_eq_zero]
    · ring
    · intro p _
      by_cases hp : allowed i p
      · have hn : s ≠ some (atRow i p) := fun he => h ⟨p,hp,he⟩
        simp [hn]
      · simp [hp]

def frequency (A : Source (Symbol κ) N) (i : CubicLetter κ) (L : ℕ) (w : A.Ω) : ℝ :=
  ((univ.filter fun t => contains L i (A.word w t)).card : ℝ) / N

variable {M : ℕ → ℕ} (D : ∀ j, Source (Symbol κ) (M j))

theorem diagonal_noise_le (a : CubicLetter κ → ℝ) (i : CubicLetter κ) (L j : ℕ)
    (h : 2 ≤ M j) :
    (rowTest a i i L).noise D j ≤ 2 * (1 + |a i|) *
      ∑ w, ‖(D j).amp w‖^2 * |frequency (D j) i L w - a i| := by
  have hc (p : Option (Locations κ L)) :
      (rowTest a i i L).coord p = diagCoord (rowSymbol i p) := by
    rcases p with _|_|⟨e,k⟩ <;> rfl
  rw [noise_diagonal D j h _ (rowSymbol i) (rowWeight i (a i)) hc (row_weight a i)]
  simp_rw [row_response]
  let f : Option (Symbol κ) → ℝ := fun s => (if contains L i s then 1 else 0) - a i
  have hf (s) : |f s| ≤ 1 + |a i| := by
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    split <;> simp
  have he (w : (D j).Ω) : (∑ t, f ((D j).word w t)) / M j = frequency (D j) i L w - a i := by
    have hn : (M j : ℝ) ≠ 0 := by exact_mod_cast (show M j ≠ 0 by omega)
    simp only [f,frequency,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Finset.sum_boole]
    field_simp
  have hb := pair_bound (D j) f ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp) h hf
  simp_rw [he] at hb
  exact hb

/-- Each retained occurrence accounts for one actual letter. The only
loss to control is the mean number of missing occurrences per slot. -/
structure CountLaw (i : CubicLetter κ) (p : ℕ → ℝ) : Prop where
  dominated : ∀ᶠ j in atTop, ∀ L w, frequency (D j) i L w ≤ p j
  loss : ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ᶠ j in atTop,
    p j - ∑ w, ‖(D j).amp w‖^2 * frequency (D j) i L w ≤ ε

theorem CountLaw.small {D : ∀ j, Source (Symbol κ) (M j)} {i : CubicLetter κ}
    {p : ℕ → ℝ} {a : CubicLetter κ → ℝ} (H : CountLaw D i p)
    (hp : Tendsto p atTop (𝓝 (a i))) (hM : Tendsto M atTop atTop) :
    Probe.Small (rowTest a i i) D := by
  intro ε hε
  let C := 2 * (1 + |a i|)
  have hc : 0 < C := by unfold C; positivity
  have hd := half_pos (div_pos hε hc)
  filter_upwards [H.loss _ hd] with L hL
  filter_upwards [hL,H.dominated,hM.eventually (eventually_ge_atTop 2),
    (Metric.tendsto_nhds.mp hp _ hd)] with j hj hu hn ht
  rw [Real.dist_eq] at ht
  refine (diagonal_noise_le D a i L j hn).trans ?_
  apply (le_div_iff₀' hc).mp
  calc
    _ ≤ ∑ w, ‖(D j).amp w‖^2 * ((p j - frequency (D j) i L w) + |p j - a i|) := by
      refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hh := abs_sub_le (frequency (D j) i L w) (p j) (a i)
      rwa [abs_sub_comm (frequency _ _ _ _) (p j),abs_of_nonneg (sub_nonneg.mpr (hu L w))] at hh
    _ ≤ _ := by
      simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,(D j).unit,one_mul]
      linarith

theorem different_colors (a : CubicLetter κ → ℝ) (i j : CubicLetter κ)
    (hc : i.1 ≠ j.1) (L n : ℕ) :
    (rowTest a i j L).noise D n = (sample D n ![.inl i,.inl j] ![.inl j,.inl i]).re := by
  have hij : i ≠ j := fun h => hc (congrArg Prod.fst h)
  have hw (p : Option (Locations κ L)) (h : p ≠ some none) : (rowTest a i j L).weight p = 0 := by
    rcases p with _|_|⟨e,k⟩
    · simp [rowTest,hij]
    · contradiction
    · by_cases hi : ColorTriple κ e.val.1 i.1 k.val.1
      · have hj : ¬ ColorTriple κ e.val.1 j.1 k.val.1 := by
          intro h'
          have he := (hi i.1).trans (h' i.1).symm
          simp [hc] at he
        simp [rowTest,orient,hj]
      · simp [rowTest,orient,hi]
  unfold Probe.noise
  rw [sum_eq_single_of_mem (some none) (mem_univ _) (fun p _ hn => by simp [hw p hn]),
    sum_eq_single_of_mem (some none) (mem_univ _) (fun p _ hn => by simp [hw p hn])]
  simp [rowTest,joint]

theorem finite_tests {D : ∀ j, Source (Symbol κ) (M j)} {a : CubicLetter κ → ℝ}
    (hs : ∀ᶠ j in atTop, Sectors (D j)) (hM : Tendsto M atTop atTop)
    {p : ℕ → CubicLetter κ → ℝ} (hp : ∀ i, Tendsto (fun j => p j i) atTop (𝓝 (a i)))
    (hcount : ∀ i, CountLaw D i (fun j => p j i))
    (hoff : ∀ i j : CubicLetter κ, i.1 = j.1 → i ≠ j → Probe.Small (rowTest a i j) D) :
    Tests D a := by
  apply Sectors.tests hs
  intro i j
  by_cases hij : i = j
  · subst j
    exact (hcount i).small (hp i) hM
  by_cases hc : i.1 = j.1
  · exact hoff i j hc hij
  intro ε hε
  have ht := (Complex.continuous_re.tendsto _).comp (Sectors.banks hs i j hc)
  refine Eventually.of_forall fun L => ?_
  simp_rw [different_colors D a i j hc]
  exact (ht.eventually (gt_mem_nhds hε)).mono fun _ he => he.le

end SecantCubic.Cut.Slot
