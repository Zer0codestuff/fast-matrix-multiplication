import SecantDegree.Width

/-! Elementary restriction to one short bank, with spectators. -/
noncomputable section
namespace SecantDegree
open Finset Equiv
open scoped Classical

variable {T : Type} {d : Fin 3 → ℕ} {A S U : Finset T} {H D w a : ℕ} {o : Fin 3}

private def shorter (d : Fin 3 → ℕ) (o : Fin 3) (H : ℕ) (i : Fin 3) : ℕ :=
  if i = o then H else d i

private def restore (x : Word d T) (y : Word (shorter d o H) T) (p : Perm T) :
    Word d T := fun i j =>
  if h : i = o then x i (p j) else ⟨(y i j).val,by simpa [shorter,h] using (y i j).isLt⟩

variable [Fintype T] {f : Form d T}

/-- Replacing one alphabet by H colors. Sum over all matchings of the
colored slots to the original letters. This intertwines all three actions. -/
private def compress (U : Finset T) (c : T → ℕ) (x : Word d T) (f : Form d T)
    (y : Word (shorter d o H) T) : ℂ :=
  ∑ p : onSet U, if ∀ j ∈ U, c (p.val j) = (y o j).val then f (restore x y p.val) else 0

private theorem compress_move (c : T → ℕ) (x : Word d T) (y : Word (shorter d o H) T)
    (f : Form d T) (q : Fin 3 → Perm T) (hq : On U (q o)) :
    compress U c x f (move q y) = compress U c x (fun z => f (move q z)) y := by
  let t : onSet U := ⟨q o,hq,fun _ => rfl⟩
  apply Eq.symm
  refine Fintype.sum_equiv (Equiv.mulRight t) _ _ fun p => ?_
  have he : (∀ j ∈ U, c (p.val j) = (y o j).val) ↔
      ∀ j ∈ U, c (p.val (q o j)) = (y o (q o j)).val := by
    refine ⟨fun h j hj => h _ (hq.mem hj), fun h j hj => ?_⟩
    have hi : On U (q o)⁻¹ := fun i h => Perm.inv_eq_iff_eq.mpr (hq i h).symm
    simpa using h _ (hi.mem hj)
  change (if _ then f (move q (restore x y p.val)) else 0) =
    if ∀ j ∈ U, c (p.val (q o j)) = (y o (q o j)).val then
      f (restore x (move q y) (p.val * q o)) else 0
  refine if_congr he (congrArg f ?_) rfl
  funext i j
  by_cases h : i = o <;> simp [restore,move,h]

private theorem compress_project (c : T → ℕ) (x : Word d T) (f : Form d T) (hs : S ⊆ U) :
    project S (compress (o := o) (H := H) U c x f) = compress U c x (project S f) := by
  funext y
  unfold project
  have he (q : rows (Fin 3) S) := compress_move c x y f q.val
    (U := U) (fun j hj => q.property o j (mt (@hs j) hj))
  simp_rw [he]
  unfold compress
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun p _ => ?_
  split <;> simp_all only [sum_const_zero,zero_div]

private theorem compress_ne (ho : 0 < H) {c : T → ℕ} (hc : Palette U H c)
    {x : Word d T} (hn : bankSum o (cells U c) f x ≠ 0) :
    compress (o := o) (H := H) U c x f ≠ 0 := by
  let y : Word (shorter d o H) T := fun i j =>
    if h : i = o then ⟨if j ∈ U then c j else 0, by
      rw [shorter,ite_eq_left h]; split
      · exact hc _ (by assumption)
      · exact ho⟩
    else ⟨(x i j).val,by simp [shorter,h]⟩
  have hy (j) (hj : j ∈ U) : (y o j).val = c j := by simp [y,hj]
  have hr (p : Perm T) : restore x y p = move (bank o p) x := by
    funext i j
    by_cases h : i = o <;> simp [restore,move,y,h,bank]
  intro hz
  apply hn
  refine Eq.trans ?_ (congrFun hz y)
  unfold compress bankSum
  rw [← sum_filter]
  simp_rw [hr]
  symm
  have mem (p : onSet U) (h : ∀ j ∈ U, c (p.val j) = (y o j).val) : p.val ∈ cells U c := by
    refine ⟨p.property.1,fun j => ?_⟩
    by_cases hj : j ∈ U
    · exact (h j hj).trans (hy j hj)
    · rw [p.property.1 j hj]
  refine sum_bij' (fun p h => ⟨_,mem p (mem_filter.mp h).2⟩)
    (fun q _ => ⟨q.val,q.property.1,fun _ => rfl⟩) (fun _ _ => mem_univ _)
    (fun q _ => mem_filter.mpr ⟨mem_univ _,fun j hj => (q.property.2 j).trans (hy j hj).symm⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Absence of a block in the indicated active slots. -/
def Absent (A : Finset T) (a : ℕ) (f : Form d T) :=
  ∀ S ⊆ A, S.card = a + 1 → project S f = 0

/-- The selected bank has an alphabet of H letters. The other banks retain
their dimensions and the new nonzero invariant still lacks an (a+1)-block. -/
def ShortModel (d : Fin 3 → ℕ) (U : Finset T) (o : Fin 3) (H a : ℕ) :=
  ∃ e : Fin 3 → ℕ, e o = H ∧ (∀ i, i ≠ o → e i = d i) ∧
    ∃ g : Form e T, Diag U g ∧ g ≠ 0 ∧ Absent U a g

private theorem realize_short (ha : Diag A f) (hz : Absent A a f)
    (hu : U ⊆ A) (ho : 0 < H) {c : T → ℕ} (hc : Palette U H c)
    (hn : bankSum o (cells U c) f ≠ 0) : ShortModel d U o H a := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  let g : Form (shorter d o H) T := compress U c x f
  have hg : Diag U g := by
    intro p hp y
    unfold g
    rw [compress_move c x y f _ hp]
    simp_rw [(ha.mono hu) p hp]
  refine ⟨shorter d o H,by simp [shorter],fun i hi => by simp [shorter,hi],
    g,hg,compress_ne ho hc hx,?_⟩
  intro S hs eq
  unfold g
  rw [compress_project c x f hs,hz S (hs.trans hu) eq]
  funext y
  simp [compress]

private theorem split_cells {c : T → ℕ} (hc : Palette U H c)
    (q : cells (U ∪ S) (fun j => if j ∈ S then H else c j)) :
    ∃ p : onSet S, ∃ r : cells U c, p.val * r.val = q.val := by
  have keep (i) (hi : i ∈ S) : q.val i ∈ S := by
    have e := q.property.2 i
    by_contra hn
    have hu := (mem_union.mp (On.mem q.property.1 (mem_union_right U hi))).resolve_right hn
    simp only [ite_eq_right hn,ite_eq_left hi] at e
    exact (hc _ hu).ne e
  have iff (i) : q.val i ∈ S ↔ i ∈ S := by
    refine ⟨fun hi => ?_,keep i⟩
    by_contra hn
    by_cases hu : i ∈ U
    · have e := q.property.2 i
      simp only [ite_eq_left hi,ite_eq_right hn] at e
      exact (hc _ hu).ne e.symm
    · exact hn ((q.property.1 i (by simp [hu,hn])) ▸ hi)
  let a (i) := if i ∈ S then q.val i else i
  have inj : Function.Injective a := by
    intro i j e
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [a,hi,hj] at e
    · exact e
    · exact (hj (e ▸ keep i hi)).elim
    · exact (hi (e.symm ▸ keep j hj)).elim
    · exact e
  let p : onSet S := ⟨Equiv.ofBijective a
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩),
    fun _ hi => ite_eq_right hi,fun _ => rfl⟩
  have ps (i) (hi : i ∈ S) : p.val i = q.val i := ite_eq_left hi
  have rs (i) (hi : i ∈ S) : (p.val⁻¹*q.val) i = i := by
    rw [Perm.mul_apply,Perm.inv_eq_iff_eq,ps i hi]
  have rn (i) (hi : i ∉ S) : (p.val⁻¹*q.val) i = q.val i := by
    rw [Perm.mul_apply,Perm.inv_eq_iff_eq,p.property.1 _ (mt (iff i).mp hi)]
  refine ⟨p,⟨p.val⁻¹*q.val,?_,?_⟩,mul_inv_cancel_left _ _⟩
  · intro i hi
    by_cases hs : i ∈ S
    · exact rs i hs
    rw [rn i hs,q.property.1 _ (by simp [hi,hs])]
  · intro i
    by_cases hs : i ∈ S
    · rw [rs i hs]
    rw [rn i hs]
    simpa only [ite_eq_right hs,ite_eq_right (mt (iff i).mp hs)] using q.property.2 i

private theorem append_cell (o : Fin 3) (f : Form d T) (h : Disjoint U S) {c : T → ℕ}
    (hc : Palette U H c) :
    bankSum o (onSet S) (bankSum o (cells U c) f) =
      bankSum o (cells (U ∪ S) (fun j => if j ∈ S then H else c j)) f := by
  let G := cells (U ∪ S) (fun j => if j ∈ S then H else c j)
  let e (z : onSet S × cells U c) : G := ⟨z.1.val*z.2.val,by
    obtain ⟨p,r⟩ := z
    have ps : p.val ∈ G := by
      refine ⟨fun i hi => p.property.1 _ (fun h => hi (mem_union_right _ h)),fun i => ?_⟩
      by_cases hi : i ∈ S
      · simp [hi,On.mem p.property.1 hi]
      · rw [p.property.1 _ hi]
    have rs : r.val ∈ G := by
      refine ⟨fun i hi => r.property.1 _ (fun h => hi (mem_union_left _ h)),fun i => ?_⟩
      by_cases hi : i ∈ U
      · simp [disjoint_left.mp h hi, disjoint_left.mp h (On.mem r.property.1 hi),r.property.2]
      · rw [r.property.1 _ hi]
    exact G.mul_mem ps rs⟩
  have bij : Function.Bijective e := by
    constructor
    · rintro ⟨p,r⟩ ⟨q,s⟩ he
      have eq : p.val*r.val = q.val*s.val := congrArg Subtype.val he
      have ep : p = q := by
        apply Subtype.ext; ext i
        by_cases hi : i ∈ S
        · have hu := disjoint_right.mp h hi
          simpa only [Perm.mul_apply,r.property.1 i hu,s.property.1 i hu] using
            DFunLike.congr_fun eq i
        · rw [p.property.1 i hi,q.property.1 i hi]
      subst q
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel eq))
    · intro q
      obtain ⟨p,r,hq⟩ := split_cells hc q
      exact ⟨(p,r),Subtype.ext hq⟩
  funext x
  unfold bankSum
  rw [← Fintype.sum_prod_type' (fun (p : onSet S) (r : cells U c) => f (move (bank o r.val) (move (bank o p.val) x)))]
  refine Fintype.sum_equiv (Equiv.ofBijective e bij) _ _ fun z => ?_
  change _ = f (move (bank o (z.1.val*z.2.val)) x)
  rw [bank_mul, move_mul]

omit [Fintype T] in
private theorem disjoint_action {c : T → ℕ} (h : Disjoint U S)
    (q : cells U c) (o : Fin 3) {p : Fin 3 → Perm T} (hp : ∀ i, On S (p i)) (x : Word d T) :
    move (bank o q.val) (move p x) = move p (move (bank o q.val) x) := by
  apply separated h _ hp
  intro i
  by_cases hi : i = o
  · simpa [bank,hi] using (show On U q.val from q.property.1)
  · simp [bank,hi,On]

private structure Active (A : Finset T) (f : Form d T) (a w : ℕ) (I : Finset (Fin 3)) : Prop where
  diag : Diag A f
  ne : f ≠ 0
  absent : Absent A a f
  narrow : ∀ i ∈ I, Narrow i A w f

private theorem Active.remaining {I : Finset (Fin 3)} (h : Active A f a w I)
    {c : T → ℕ} (hn : bankSum o (cells U c) f ≠ 0)
    (hw : Narrow o (A \ U) w (bankSum o (cells U c) f)) :
    Active (A \ U) (bankSum o (cells U c) f) a w (insert o I) := by
  have dis : Disjoint U (A \ U) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  refine ⟨?_,hn,?_,?_⟩
  · intro p hp x
    refine sum_congr rfl fun q _ => ?_
    rw [disjoint_action dis q o (fun _ => hp),h.diag.mono sdiff_subset _ hp]
  · intro S hs he
    funext x
    unfold project bankSum
    rw [sum_comm]
    let _ : DecidableEq (Fin 3) := fun _ _ => Classical.propDecidable _
    have eq (q : cells U c) : ∑ p : rows (Fin 3) S,
        f (move (bank o q.val) (move p.val x)) = 0 := by
      have z := congrFun (h.absent S (hs.trans sdiff_subset) he) (move (bank o q.val) x)
      simp only [project,Pi.zero_apply, div_eq_zero_iff, Nat.cast_eq_zero,
        Fintype.card_ne_zero, or_false] at z
      exact (sum_congr rfl fun p _ =>
        congrArg f (disjoint_action (dis.mono_right hs) q o p.property x)).trans z
    simp [eq]
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact hw
    intro S hs he
    funext x
    unfold bankSum
    rw [sum_comm]
    refine sum_eq_zero fun q _ => ?_
    have z := congrFun (h.narrow i hi S (hs.trans sdiff_subset) he) (move (bank o q.val) x)
    refine Eq.trans ?_ z
    refine sum_congr rfl fun p _ => congrArg f (disjoint_action (dis.mono_right hs) q o ?_ x)
    intro k
    by_cases hk : k = i
    · simpa [bank,hk] using (show On S p.val from p.property.1)
    · simp [bank,hk,On]

private theorem empty_sum (o : Fin 3) (f : Form d T) :
    bankSum o (cells ∅ (fun _ => 0)) f = f := by
  funext x
  unfold bankSum
  rw [sum_eq_single 1]
  · have e : bank o (1 : Perm T) = 1 := by funext i; simp [bank]
    change f (move (bank o 1) x) = _
    rw [e]; rfl
  · intro q _ hn
    exact (hn (Subtype.ext (Equiv.ext fun j => q.property.1 j (notMem_empty _)))).elim
  · simp

/-- Fill disjoint rows with more than w slots each until the unused part
has width at most w. H filled rows already contain at least half the slots. -/
private theorem restrict_bank {I : Finset (Fin 3)} (h : Active A f a w I)
    (o : Fin 3) (ho : 0 < H) (hw : A.card < (H+1)*(w+1)) :
    (∃ U ⊆ A, A.card ≤ 2 * U.card ∧ ShortModel d U o H a) ∨
    ∃ B : Finset T, ∃ g : Form d T, B ⊆ A ∧ A.card < 2 * B.card ∧ Active B g a w (insert o I) := by
  let ok (n : ℕ) := ∃ U ⊆ A, ∃ c, Palette U n c ∧ n * (w+1) ≤ U.card ∧ bankSum o (cells U c) f ≠ 0
  let sizes := (range (H+1)).filter ok
  have hz : ok 0 := ⟨∅,empty_subset _,fun _ => 0,by simp [Palette],by simp,
    by rw [empty_sum]; exact h.ne⟩
  have non : sizes.Nonempty := ⟨0,mem_filter.mpr ⟨by simp,hz⟩⟩
  let n := sizes.max' non
  have hn : n ∈ sizes := max'_mem _ _
  have le : n ≤ H := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hn).1)
  obtain ⟨U,hu,c,hc,hl,ne⟩ := (mem_filter.mp hn).2
  by_cases big : A.card ≤ 2 * U.card
  · exact Or.inl ⟨U,hu,big,realize_short h.diag h.absent hu ho
      (fun j hj => lt_of_lt_of_le (hc j hj) le) ne⟩
  have lt : n < H := by
    by_contra! hle
    have := Nat.mul_le_mul_right (w+1) hle
    have := Nat.mul_le_mul_right (w+1) (show H+1 ≤ 2*H by omega)
    rw [mul_assoc] at this
    omega
  refine Or.inr ⟨A \ U,_,sdiff_subset,by rw [card_sdiff_of_subset hu]; omega,
    h.remaining ne ?_⟩
  intro S hs hw'
  by_contra hne
  have dis : Disjoint U S := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hs hj)).2 hi
  have hm : n+1 ∈ sizes := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),U ∪ S,union_subset hu (hs.trans sdiff_subset),
      fun j => if j ∈ S then n else c j,?_,?_,?_⟩
    · intro j hj
      dsimp only
      split
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hc j ((mem_union.mp hj).resolve_right (by assumption)))
    · rw [card_union_of_disjoint dis,add_mul,one_mul]; omega
    · rwa [← append_cell o f dis hc]
  exact Nat.not_succ_le_self n (le_max' _ _ hm)

/-- The three-way short-bank argument, proved without branching assumptions. -/
theorem short_bank_dichotomy (ha : Diag A f) (hn : f ≠ 0)
    (hz : Absent A a f) (ho : 0 < H) (hw : 8 * (A.card / (H+1))^3 < A.card) :
    ∃ U ⊆ A, A.card ≤ 8 * U.card ∧ ∃ o, ShortModel d U o H a := by
  let w := A.card / (H+1)
  have size : A.card < (H+1)*(w+1) := by
    have := Nat.mod_lt A.card (by omega : 0 < H+1)
    have h := Nat.mod_add_div A.card (H+1)
    change _ + (H+1)*w = _ at h
    rw [mul_add,mul_one]; omega
  have start : Active A f a w ∅ := ⟨ha,hn,hz,by simp⟩
  rcases restrict_bank start 0 ho size with ⟨U,hu,le,m⟩ | ⟨B,g,hb,lb,b⟩
  · exact ⟨U,hu,by omega,0,m⟩
  rcases restrict_bank b 1 ho ((card_le_card hb).trans_lt size) with ⟨U,hu,le,m⟩ | ⟨C,u,hc,lc,c⟩
  · exact ⟨U,hu.trans hb,by omega,1,m⟩
  rcases restrict_bank c 2 ho ((card_le_card (hc.trans hb)).trans_lt size) with ⟨U,hu,le,m⟩ |
    ⟨E,v,_,le,e⟩
  · exact ⟨U,hu.trans (hc.trans hb),by omega,2,m⟩
  have bound := three_width (w := w) e.diag e.ne (fun i => e.narrow i (by fin_cases i <;> decide))
  change 8 * w^3 < A.card at hw
  omega

/-- Apply (5) with the selected bank omitted. -/
theorem short_bank_bound (hd : ∀ i, d i ≤ D) (ha : Diag A f) (hn : f ≠ 0)
    (hz : Absent A a f) (ho : 0 < H) (hw : 8 * (A.card / (H+1))^3 < A.card) :
    A.card ≤ 8 * (a * (1 + 2 * D) + a^2 * H) := by
  obtain ⟨U,_,le,o,e,he,hd',g,hg,ne,absent⟩ := short_bank_dichotomy ha hn hz ho hw
  refine le.trans (Nat.mul_le_mul_left _ ?_)
  by_contra! h
  obtain ⟨S,hs,eq,hne⟩ := two_bank_bounded o
    (fun i hi => (hd' i hi).trans_le (hd i)) he.le hg ne a h
  exact hne (absent S hs eq)

end SecantDegree
