import SecantCubic.CubicCover

/-!
# Finite extremal weight selection

Choose a word of maximal row concentration under equivariant linear maps,
remove unused coordinates and project to that weight. A concentration score
is the sum of the odd numbers 1,3,... along each row, hence the sum of row
squares. No representation-theoretic classification is assumed here.
-/

noncomputable section
namespace SecantCubic
open Finset Equiv
open scoped Classical

variable {κ : CubicFormat} {D E F : κ.Color → ℕ} {p : ℕ}

namespace Selection

abbrev Action (κ : CubicFormat) (p : ℕ) :=
  (c : κ.Color) → Perm (Fin p × Fin (κ.mult c))

def act (π : Action κ p) (f : CubicForm κ D (Fin p)) := f ∘ moveCubicWord π

/-- Linear transport respecting every independent position permutation. -/
structure Transport (κ : CubicFormat) (p : ℕ) (D E : κ.Color → ℕ) where
  map : CubicForm κ D (Fin p) →ₗ[ℂ] CubicForm κ E (Fin p)
  equivariant : ∀ π f, map (act π f) = act π (map f)

namespace Transport

def refl (κ : CubicFormat) (p : ℕ) (D : κ.Color → ℕ) : Transport κ p D D :=
  ⟨LinearMap.id,fun _ _ => rfl⟩

def thenMap (M : Transport κ p D E) (N : Transport κ p E F) : Transport κ p D F :=
  ⟨N.map.comp M.map, fun π f => by
    simp only [LinearMap.comp_apply, M.equivariant, N.equivariant]⟩

variable (M : Transport κ p D E)

theorem inv {f : CubicForm κ D (Fin p)} (hf : CubicInv f) : CubicInv (M.map f) := by
  constructor
  · intro σ w
    have h : act (slotPerm σ) f = f := funext (hf.1 σ)
    exact congrFun ((M.equivariant _ f).symm.trans (congrArg M.map h)) w
  · intro τ w
    have h : act (internalPerm τ) f = f := funext (hf.2 τ)
    exact congrFun ((M.equivariant _ f).symm.trans (congrArg M.map h)) w

theorem project (S : Finset (Fin p)) (f : CubicForm κ D (Fin p)) :
    M.map (cubicProject S f) = cubicProject S (M.map f) := by
  let G := (c : κ.Color) → Perm (↥S × Fin (κ.mult c))
  have eq {d : κ.Color → ℕ} (g : CubicForm κ d (Fin p)) :
      cubicProject S g = (Fintype.card G : ℂ)⁻¹ • ∑ π : G, act (blockPerm S π) g := by
    funext w
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rfl
  simp only [eq, map_smul, map_sum, M.equivariant]

theorem survives {f : CubicForm κ D (Fin p)} {r : ℕ} (h : CubicSurvives (M.map f) r) :
    CubicSurvives f r := by
  obtain ⟨L,hL,hr,hn⟩ := h
  have he (l : List (Finset (Fin p))) (g : CubicForm κ D (Fin p)) :
      M.map (cubicProjections l g) = cubicProjections l (M.map g) := by
    induction l generalizing g with
    | nil => rfl
    | cons S l ih => simp only [cubicProjections, ih, M.project]
  refine ⟨L,hL,hr,fun h0 => hn ?_⟩
  rw [← he,h0,map_zero]

end Transport

abbrev Rows (κ : CubicFormat) (D : κ.Color → ℕ) := (c : κ.Color) → Fin (D c) → ℕ

def rows (w : CubicWord κ D (Fin p)) : Rows κ D :=
  fun c x => (univ.filter fun t => w c t = x).card

def heights (r : Rows κ D) (i : κ.Color × ℕ) : ℕ :=
  (univ.filter fun x => i.2 < r i.1 x).card

theorem rows_act (π : Action κ p) (w : CubicWord κ D (Fin p)) :
    rows (moveCubicWord π w) = rows w := by
  funext c x
  change (univ.filter (fun t => w c (π c t) = x)).card = (univ.filter (fun t => w c t = x)).card
  rw [card_filter,card_filter]
  exact Equiv.sum_comp (π c) (fun t => if w c t = x then 1 else 0)

theorem rows_total (w : CubicWord κ D (Fin p)) (c : κ.Color) :
    ∑ x, rows w c x = κ.mult c * p := by
  simpa [rows, mul_comm] using sum_fiberwise univ (w c) (fun _ => (1 : ℕ))

theorem rows_le (w : CubicWord κ D (Fin p)) (c : κ.Color) (x : Fin (D c)) :
    rows w c x ≤ κ.mult c * p :=
  (single_le_sum (f := rows w c) (fun _ _ => Nat.zero_le _) (mem_univ x)).trans_eq (rows_total w c)

theorem heights_total (w : CubicWord κ D (Fin p)) (c : κ.Color) :
    ∑ j ∈ range (κ.mult c * p), heights (rows w) (c,j) = κ.mult c * p := by
  change ∑ j ∈ range (κ.mult c * p), (univ.filter (fun x => j < rows w c x)).card = _
  simp only [card_filter]
  rw [sum_comm, ← rows_total w c]
  refine sum_congr rfl fun x _ => ?_
  rw [rows_total w c, ← card_filter]
  have eq : (range (κ.mult c * p)).filter (fun j => j < rows w c x) = range (rows w c x) := by
    ext j
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    exact fun h => lt_of_lt_of_le h (rows_le w c x)
  rw [eq, card_range]

def score (w : CubicWord κ D (Fin p)) : ℕ :=
  ∑ c, ∑ j ∈ range (κ.mult c * p), heights (rows w) (c,j) * (2*j+1)

theorem score_bound (w : CubicWord κ D (Fin p)) :
    score w ≤ ∑ c : κ.Color, κ.mult c * p * (2 * (κ.mult c * p) + 1) := by
  refine sum_le_sum fun c _ => ?_
  conv_rhs => lhs; rw [← heights_total w c]
  rw [sum_mul]
  exact sum_le_sum fun j hj => Nat.mul_le_mul_left _ (by have := mem_range.mp hj; omega)


def keep (p : ℕ) (r : Rows κ D) : Transport κ p D D where
  map :=
    { toFun := fun f w => if rows w = r then f w else 0
      map_add' := by intro f g; funext w; by_cases h : rows w = r <;> simp [h]
      map_smul' := by intro a f; funext w; by_cases h : rows w = r <;> simp [h] }
  equivariant := by
    intro π f; funext w
    change (if rows w = r then f (moveCubicWord π w) else 0) =
      if rows (moveCubicWord π w) = r then f (moveCubicWord π w) else 0
    rw [rows_act]

def rename (p : ℕ) (e : (c : κ.Color) → Fin (E c) → Fin (D c)) : Transport κ p D E where
  map :=
    { toFun := fun f w => f (fun c t => e c (w c t))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  equivariant := fun _ _ => rfl

/-- An intrinsic condition on a form and its column data. -/
def Selected (f : CubicForm κ D (Fin p)) (n : κ.Color × ℕ → ℕ) : Prop :=
  ∃ w : CubicWord κ D (Fin p), f w ≠ 0 ∧ n = heights (rows w) ∧
    (∀ y, f y ≠ 0 → rows y = rows w) ∧
    ∀ (E : κ.Color → ℕ) (_ : ∀ c, E c ≤ D c) (M : Transport κ p D E) (x : CubicWord κ E (Fin p)),
      M.map f x ≠ 0 → score x ≤ score w

def used (w : CubicWord κ D (Fin p)) (c : κ.Color) :=
  univ.filter (fun x => 0 < rows w c x)

def smallDim (w : CubicWord κ D (Fin p)) (c : κ.Color) := (used w c).card

def coords (w : CubicWord κ D (Fin p)) (c : κ.Color) :
    Fin (smallDim w c) ≃ ↥(used w c) := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

def reduced (w : CubicWord κ D (Fin p)) : CubicWord κ (smallDim w) (Fin p) :=
  fun c t => (coords w c).symm ⟨w c t, mem_filter.mpr
    ⟨mem_univ _,card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩⟩

theorem reduced_apply (w : CubicWord κ D (Fin p)) (c : κ.Color)
    (t : Fin p × Fin (κ.mult c)) : (coords w c (reduced w c t)).val = w c t := by
  simp [reduced]

theorem reduced_rows (w : CubicWord κ D (Fin p)) (c : κ.Color) (x : Fin (smallDim w c)) :
    rows (reduced w) c x = rows w c (coords w c x).val := by
  unfold rows
  congr 1
  apply filter_congr
  intro t _
  rw [← reduced_apply w c t, Subtype.val_inj, Equiv.apply_eq_iff_eq]

theorem reduced_heights (w : CubicWord κ D (Fin p)) :
    heights (rows (reduced w)) = heights (rows w) := by
  funext ⟨c,j⟩
  change (univ.filter (fun x => j < rows (reduced w) c x)).card =
    (univ.filter (fun x => j < rows w c x)).card
  refine card_bij (fun x _ => (coords w c x).val) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (reduced_rows w c x) ▸ (mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ h => (coords w c).injective (Subtype.ext h)
  · intro y hy
    have h := (mem_filter.mp hy).2
    let y' : ↥(used w c) := ⟨y,mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (Nat.zero_le j) h⟩⟩
    refine ⟨(coords w c).symm y', mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp [y']⟩
    rw [reduced_rows, apply_symm_apply]
    exact h


/-- Selection keeps every block-vanishing condition and reflects survival.
The target alphabet has exactly the first-column height, including at degree zero. -/
theorem select (f : CubicForm κ D (Fin p)) (hn : f ≠ 0) :
    ∃ (n : κ.Color × ℕ → ℕ) (M : Transport κ p D (fun c => n (c,0))),
      (∀ c, n (c,0) ≤ D c) ∧ Selected (M.map f) n := by
  let P (k : ℕ) := ∃ (E : κ.Color → ℕ) (_ : ∀ c, E c ≤ D c)
    (M : Transport κ p D E) (x : CubicWord κ E (Fin p)), M.map f x ≠ 0 ∧ score x = k
  let B := ∑ c : κ.Color, κ.mult c * p * (2 * (κ.mult c * p) + 1)
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hn
  have hP : P (score z) := ⟨D,fun _ => le_rfl,Transport.refl κ p D,z,hz,rfl⟩
  have hmax : P (Nat.findGreatest P B) := Nat.findGreatest_spec (score_bound z) hP
  obtain ⟨E,hE,M,w,hw,heq⟩ := hmax
  have hD (c : κ.Color) : smallDim w c ≤ D c :=
    (card_le_univ (used w c)).trans (by simpa using hE c)
  let N := M.thenMap (rename (κ := κ) (D := E) (E := smallDim w) p
    (fun c x => (coords w c x).val))
  let J := N.thenMap (keep p (rows (reduced w)))
  have hJ : J.map f (reduced w) ≠ 0 := by
    change (if rows (reduced w) = rows (reduced w) then
      M.map f (fun c t => (coords w c (reduced w c t)).val) else 0) ≠ 0
    simp only [ite_true, reduced_apply]; exact hw
  suffices hh : Selected (J.map f) (heights (rows w)) from ⟨heights (rows w),J,hD,hh⟩
  refine ⟨reduced w,hJ,(reduced_heights w).symm,?_,?_⟩
  · intro y hy
    change (if rows y = rows (reduced w) then N.map f y else 0) ≠ 0 at hy
    by_contra h
    exact hy (ite_eq_right h)
  · intro F hF K x hx
    have hP' : P (score x) := ⟨F,fun c => (hF c).trans (hD c),J.thenMap K,x,hx,rfl⟩
    have hle : score x ≤ Nat.findGreatest P B := Nat.le_findGreatest (score_bound x) hP'
    rw [← heq] at hle
    unfold score; rw [reduced_heights]; exact hle

/-- The orbit incidence matrix carries position permutations to position permutations. -/
def incidence (x : CubicWord κ D (Fin p)) (y : CubicWord κ E (Fin p)) :
    Transport κ p D E where
  map :=
    { toFun := fun f z => ∑ π : Action κ p,
        if moveCubicWord π y = z then f (moveCubicWord π x) else 0
      map_add' := by
        intro f g
        funext z
        simp only [Pi.add_apply, ← sum_add_distrib]
        exact sum_congr rfl fun π _ => by split <;> simp
      map_smul' := by
        intro a f
        funext z
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun π _ => by split <;> simp }
  equivariant := by
    intro σ f
    funext z
    change (∑ π : Action κ p, if moveCubicWord π y = z then
        f (moveCubicWord σ (moveCubicWord π x)) else 0) =
      ∑ π : Action κ p, if moveCubicWord π y = moveCubicWord σ z then
        f (moveCubicWord π x) else 0
    refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun π => ?_
    have hi : Function.Injective (moveCubicWord (D := E) σ) := by
      intro v u h
      funext c t
      simpa [moveCubicWord] using congrFun (congrFun h c) ((σ c)⁻¹ t)
    change (if moveCubicWord π y = z then f (moveCubicWord σ (moveCubicWord π x)) else 0) =
      if moveCubicWord σ (moveCubicWord π y) = moveCubicWord σ z then
        f (moveCubicWord σ (moveCubicWord π x)) else 0
    simp only [hi.eq_iff]

/-- Every Young row sum of higher concentration vanishes, at every test word. -/
theorem Selected.row_sum_zero {f : CubicForm κ D (Fin p)} {n : κ.Color × ℕ → ℕ}
    (hs : Selected f n) (x : CubicWord κ D (Fin p)) (y : CubicWord κ E (Fin p))
    (hE : ∀ c, E c ≤ D c)
    (hy : (∑ c, ∑ j ∈ range (κ.mult c * p), n (c,j) * (2*j+1)) < score y) :
    ∑ π : Action κ p with moveCubicWord π y = y, f (moveCubicWord π x) = 0 := by
  obtain ⟨w,_,rfl,_,hmax⟩ := hs
  rw [sum_filter]
  by_contra hn
  exact hy.not_ge (hmax E hE (incidence x y) y hn)

/-- The selected word itself attains the largest nonvanishing concentration. -/
theorem Selected.row_sum_ne {f : CubicForm κ D (Fin p)} {n : κ.Color × ℕ → ℕ}
    (hs : Selected f n) :
    ∃ w : CubicWord κ D (Fin p), heights (rows w) = n ∧
      ∑ π : Action κ p with moveCubicWord π w = w, f (moveCubicWord π w) ≠ 0 := by
  obtain ⟨w,hw,rfl,_⟩ := hs
  refine ⟨w,rfl,?_⟩
  let S := univ.filter (fun π : Action κ p => moveCubicWord π w = w)
  have hpos : 0 < S.card := card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have he (π : Action κ p) (hπ : π ∈ S) : f (moveCubicWord π w) = f w :=
    congrArg f (mem_filter.mp hπ).2
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') hw

end Selection
end SecantCubic

