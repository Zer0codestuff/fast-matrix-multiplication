import SecantCubic.SignedInteractions

/-!
# Dominance of a word occurring in a Specht module

A stabilizer-fixed vector has a nonzero coordinate in the signed model
obtained by peeling all columns. The labels of any one column must be
distinct in that coordinate. Counting in the first k columns gives
dominance, including its equality case for the extremal score.
-/
noncomputable section
namespace SecantCubic.WordType
open Finset Equiv Matrix YD YoungIdem YoungOrth YoungRep SignedModel
open scoped Classical ComplexOrder

variable {N d : ℕ}

def count {P : Type} [Fintype P] (w : P → Fin d) (x : Fin d) :=
  (univ.filter fun a => w a = x).card

def cols {P : Type} [Fintype P] (w : P → Fin d) (j : ℕ) :=
  (univ.filter fun x => j < count w x).card

theorem count_comp {P Q : Type} [Fintype P] [Fintype Q] (w : P → Fin d) (e : Q ≃ P) :
    count (w ∘ e) = count w := by
  funext x
  exact card_bij (fun a _ => e a)
    (fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h => e.injective h)
    (fun b hb => ⟨e.symm b,by simpa using hb,e.apply_symm_apply _⟩)

theorem cols_comp {P Q : Type} [Fintype P] [Fintype Q] (w : P → Fin d) (e : Q ≃ P) :
    cols (w ∘ e) = cols w := by
  funext j
  simp only [cols,count_comp]

theorem cols_zero (w : Fin N → Fin d) (j : ℕ) (hj : N ≤ j) : cols w j = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro x _
  exact not_lt_of_ge ((card_le_univ _).trans ((Fintype.card_fin N).le.trans hj))

theorem cols_prefix (w : Fin N → Fin d) (k : ℕ) :
    ∑ j ∈ range k, cols w j = ∑ x, min k (count w x) := by
  have e (j) : cols w j = ∑ x, if j < count w x then 1 else 0 := by
    simp [cols]
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have h : (range k).filter (fun j => j < count w x) = range (min k (count w x)) := by
    ext j
    simp [lt_min_iff]
  rw [sum_boole,h,card_range,Nat.cast_id]

theorem cols_total (w : Fin N → Fin d) : ∑ j ∈ range N, cols w j = N := by
  rw [cols_prefix]
  have h (x) : count w x ≤ N := (card_le_univ _).trans (Fintype.card_fin N).le
  simp_rw [min_eq_right (h _)]
  apply Eq.trans _ (Fintype.card_fin N)
  exact (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := w)
    (fun _ _ => mem_univ _)).symm.trans card_univ

theorem diag_total (μ : YDiag N) : ∑ j ∈ range N, μ.1.colLen j = N :=
  (cells_card_eq_sum_colLen μ.1 ((width_le_card _).trans μ.2.le)).symm.trans μ.2

theorem diag_zero (μ : YDiag N) (j : ℕ) (hj : N ≤ j) : μ.1.colLen j = 0 := by
  by_contra hn
  have h : (0,j) ∈ μ.1 := μ.1.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hn)
  exact (not_lt_of_ge (μ.2.le.trans hj)) (mem_col_lt_card h)

def points (N : ℕ) (a : ℕ → ℕ) := ∑ j ∈ range N, a j * (2*j+1)

theorem points_identity (a : ℕ → ℕ) (n : ℕ) :
    points n a + 2 * ∑ k ∈ range n, ∑ j ∈ range k, a j =
      (2*n-1) * ∑ j ∈ range n, a j := by
  induction n with
  | zero => simp [points]
  | succ n ih =>
    unfold points at *
    rw [sum_range_succ,sum_range_succ (f := fun k => ∑ j ∈ range k, a j),
      sum_range_succ (f := a)]
    cases n with
    | zero => simp
    | succ n =>
      rw [show 2*(n+1+1)-1=2*n+3 by omega]
      rw [show 2*(n+1)-1=2*n+1 by omega] at ih
      linear_combination ih

theorem points_strict {a b : ℕ → ℕ}
    (ht : ∑ j ∈ range N, a j = ∑ j ∈ range N, b j)
    (hd : ∀ k ≤ N, ∑ j ∈ range k, a j ≤ ∑ j ∈ range k, b j)
    (hs : points N a ≤ points N b) :
    ∀ j < N, a j = b j := by
  have e := points_identity a N
  rw [ht] at e
  have hsum : ∑ k ∈ range N, ∑ j ∈ range k, a j =
      ∑ k ∈ range N, ∑ j ∈ range k, b j := by
    have le := sum_le_sum (s := range N) fun k hk => hd k (mem_range.mp hk).le
    have := points_identity b N
    omega
  have hp (k) (hk : k ≤ N) : ∑ j ∈ range k, a j = ∑ j ∈ range k, b j := by
    rcases hk.eq_or_lt with rfl | h
    · exact ht
    · exact (sum_eq_sum_iff_of_le (fun l hl => hd l (mem_range.mp hl).le)).mp hsum k (mem_range.mpr h)
  intro j hj
  have h := hp (j+1) hj
  rw [sum_range_succ,sum_range_succ,hp j hj.le] at h
  exact Nat.add_left_cancel h


theorem row_count (μ : YDiag N) (hd : height μ.1 ≤ d) (x : Fin d) :
    count (rowWord μ hd) x = μ.1.rowLen x.val := by
  let T := rowMajorSYT μ.1
  let e := (finCongr μ.2.symm).trans T.toEquiv
  rw [μ.1.rowLen_eq_card]
  refine card_bij (fun a _ => (e a).val) ?_ ?_ ?_
  · intro a ha
    exact YoungDiagram.mem_row_iff.mpr ⟨(e a).property,congrArg Fin.val (mem_filter.mp ha).2⟩
  · intro a _ b _ he
    exact e.injective (Subtype.ext he)
  · intro b hb
    obtain ⟨hmem,he⟩ := YoungDiagram.mem_row_iff.mp hb
    obtain ⟨a,ha⟩ := e.surjective ⟨b,hmem⟩
    refine ⟨a,mem_filter.mpr ⟨mem_univ _, Fin.ext ?_⟩,congrArg Subtype.val ha⟩
    change (e a).val.1 = _
    rw [ha]
    exact he

theorem row_cols (μ : YDiag N) (hd : height μ.1 ≤ d) :
    cols (rowWord μ hd) = μ.1.colLen := by
  funext j
  simp only [cols,row_count]
  rw [μ.1.colLen_eq_card]
  refine card_bij (fun x _ => (x.val,j)) ?_ ?_ ?_
  · intro x hx
    exact YoungDiagram.mem_col_iff.mpr
      ⟨(YoungDiagram.mem_cells _).mpr (μ.1.mem_iff_lt_rowLen.mpr (mem_filter.mp hx).2),rfl⟩
  · intro a _ b _ he
    exact Fin.ext (congrArg Prod.fst he)
  · rintro ⟨i,l⟩ hl
    obtain ⟨h,he⟩ := YoungDiagram.mem_col_iff.mp hl
    change l = j at he
    subst l
    have hm := (YoungDiagram.mem_cells _).mp h
    have hi : i < d := lt_of_lt_of_le
      (μ.1.mem_iff_lt_colLen.mp (μ.1.up_left_mem le_rfl (Nat.zero_le _) hm)) hd
    exact ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,μ.1.mem_iff_lt_rowLen.mp hm⟩,rfl⟩

/-- A nonzero fixed vector yields pairwise disjoint realizations of the
first k columns with each letter occurring at most once per column. -/
theorem column_sets (μ : YDiag N) (w : Fin N → Fin d) (x : SYT μ.1 → ℂ) (hx : x ≠ 0)
    (hs : ∀ a b, w a = w b → yMatN μ (swap a b) *ᵥ x = x) (k : ℕ) :
    ∃ B : ℕ → Finset (Fin N),
      (∀ j < k, (B j).card = μ.1.colLen j) ∧
      (∀ j < k, Set.InjOn w (B j)) ∧ (range k : Set ℕ).PairwiseDisjoint B := by
  obtain ⟨P⟩ := signedFrame_of_chain (chain μ k (2*k) le_rfl)
  obtain ⟨σ,hσ⟩ : ∃ σ, orbit μ P.B x σ ≠ 0 := by
    by_contra! h
    apply hx
    apply dotProduct_star_self_eq_zero.mp
    rw [← orbit_isometry μ P.B P.gram]
    simp [h]
  let l (j : ℕ) (hj : j < k) : Fin (2*k) := ⟨j,by omega⟩
  let B (j : ℕ) := (block μ k j).map σ.symm.toEmbedding
  refine ⟨B,fun j hj => ?_,fun j hj => ?_,?_⟩
  · rw [show (B j).card = (block μ k j).card from card_map _]
    exact (block_card μ k (l j hj)).trans (peelPop_odd _ _ _ hj)
  · intro a ha b hb he
    by_contra hne
    have h := P.swap_character x σ (l j hj) ha hb hne
    rw [← orbit_equivariant,hs a b he,eps,ite_eq_left (show (l j hj).val < k from hj),
      neg_smul,one_smul] at h
    apply hσ
    funext j
    have H := congrFun h j
    simp only [Pi.neg_apply] at H
    change _ = (0 : ℂ)
    linear_combination H / 2
  · intro i hi j hj hij
    apply (disjoint_map σ.symm.toEmbedding).mpr
    apply labels_disjoint μ (l i (mem_range.mp hi)) (some (l j (mem_range.mp hj)))
    exact fun e => hij (congrArg Fin.val (Option.some.inj e))


theorem dominance (μ : YDiag N) (w : Fin N → Fin d) (x : SYT μ.1 → ℂ) (hx : x ≠ 0)
    (hs : ∀ a b, w a = w b → yMatN μ (swap a b) *ᵥ x = x) (k : ℕ) :
    ∑ j ∈ range k, μ.1.colLen j ≤ ∑ j ∈ range k, cols w j := by
  obtain ⟨B,hc,hi,hdis⟩ := column_sets μ w x hx hs k
  let A := (range k).biUnion B
  have he : ∑ j ∈ range k, μ.1.colLen j = A.card := by
    rw [show A.card = ∑ j ∈ range k, (B j).card from card_biUnion hdis]
    exact sum_congr rfl fun j hj => (hc j (mem_range.mp hj)).symm
  rw [he,cols_prefix,card_eq_sum_card_fiberwise (s := A) (f := w)
    (t := univ) (fun _ _ => mem_univ _)]
  refine sum_le_sum fun y _ => le_min ?_ (card_le_card (filter_subset_filter _ (subset_univ _)))
  have heq : A.filter (fun a => w a = y) =
      (range k).biUnion (fun j => (B j).filter fun a => w a = y) := by
    ext a
    simp [A,← and_assoc,exists_and_right]
  rw [heq]
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _j ∈ range k, 1 := by
      refine sum_le_sum fun j hj => card_le_one.mpr ?_
      intro a ha b hb
      exact hi j (mem_range.mp hj) (mem_filter.mp ha).1 (mem_filter.mp hb).1
        ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    _ = _ := by simp

theorem shape_of_points (μ : YDiag N) (w : Fin N → Fin d) (x : SYT μ.1 → ℂ) (hx : x ≠ 0)
    (hs : ∀ a b, w a = w b → yMatN μ (swap a b) *ᵥ x = x)
    (hscore : points N μ.1.colLen ≤ points N (cols w)) :
    μ.1.colLen = cols w := by
  funext j
  rcases lt_or_ge j N with h | h
  · exact points_strict ((diag_total μ).trans (cols_total w).symm)
      (fun k _ => dominance μ w x hx hs k) hscore j h
  · rw [cols_zero w j h,diag_zero μ j h]

theorem height_le (μ : YDiag N) (w : Fin N → Fin d) (x : SYT μ.1 → ℂ) (hx : x ≠ 0)
    (hs : ∀ a b, w a = w b → yMatN μ (swap a b) *ᵥ x = x) :
    height μ.1 ≤ d := by
  have h := dominance μ w x hx hs 1
  simp only [sum_range_one] at h
  exact h.trans ((card_le_univ _).trans (Fintype.card_fin _).le)

end SecantCubic.WordType
