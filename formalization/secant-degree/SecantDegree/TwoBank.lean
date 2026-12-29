import SecantDegree.Adaptive

/-! Omission of one bank on diagonal invariants and the two-bank growth estimate. -/
noncomputable section
namespace SecantDegree
open Finset Equiv
open scoped Classical

variable {T : Type} {d : Fin 3 → ℕ} {S A : Finset T} {f : Form d T}

abbrev Other (o : Fin 3) := {i : Fin 3 // i ≠ o}

-- Match the generic permutation and cut definitions on the two index types.
local instance : DecidableEq (Fin 3) := fun _ _ => Classical.propDecidable _
local instance (o : Fin 3) : DecidableEq (Other o) := fun _ _ => Classical.propDecidable _

private theorem other_card (o : Fin 3) : Fintype.card (Other o) = 2 := by
  simp [Other, Fintype.card_subtype_compl]

private def liftPair (o : Fin 3) (q : Other o → Perm T) (i : Fin 3) : Perm T :=
  if h : i ≠ o then q ⟨i,h⟩ else 1

private theorem lift_on {o : Fin 3} {q : Other o → Perm T} (hq : ∀ i, On S (q i)) :
    ∀ i, On S (liftPair o q i) := by
  intro i j hj
  unfold liftPair
  split
  · exact hq _ j hj
  · rfl

variable [Fintype T]

/-- Independent averages in the two banks different from o. -/
def projectTwo (o : Fin 3) (S : Finset T) (f : Form d T) (x : Word d T) :=
  (∑ p : rows (Other o) S, f (move (liftPair o p.val) x)) / Fintype.card (rows (Other o) S)

private theorem two_absorb (o : Fin 3) (h : S ⊆ A) (f : Form d T) :
    projectTwo o A (projectTwo o S f) = projectTwo o A f := by
  funext x
  unfold projectTwo
  simp_rw [← sum_div]
  rw [sum_comm]
  have e (q : rows (Other o) S) :
      ∑ p : rows (Other o) A, f (move (liftPair o q.val) (move (liftPair o p.val) x)) =
      ∑ p : rows (Other o) A, f (move (liftPair o p.val) x) := by
    let a : rows (Other o) A := ⟨q.val, fun i j hj => q.property i j (mt (@h j) hj)⟩
    refine Fintype.sum_equiv (Equiv.mulRight a) _ _ fun p => congrArg f ?_
    funext i j
    by_cases hi : i ≠ o <;> simp [move,liftPair,hi,a]
  simp_rw [e]
  simp [mul_div_cancel_left₀, Fintype.card_ne_zero]

/-- Equation (4). Normalize each triple of permutations by its omitted entry. -/
theorem omit_bank (o : Fin 3) (ha : Diag A f) (hs : S ⊆ A) :
    project S f = projectTwo o S f := by
  have diag := ha.mono hs
  have sym : Sym S (projectTwo o S f) := by
    intro q hq x
    let a : rows (Other o) S := ⟨fun i => q i.val, fun i => hq i.val⟩
    let b : rows (Other o) S := ⟨fun _ => q o,fun _ => hq o⟩
    unfold projectTwo
    congr 1
    refine Fintype.sum_equiv ((Equiv.mulLeft a).trans (Equiv.mulRight b⁻¹)) _ _ fun p => ?_
    rw [← diag (q o)⁻¹ (fun j hj => Perm.inv_eq_iff_eq.mpr (hq o j hj).symm)]
    apply congrArg f
    funext i j
    by_cases hi : i = o <;> simp [move,liftPair,hi,a,b]
  rw [← sym.project_eq]
  funext x
  unfold project projectTwo
  simp_rw [← sum_div]
  rw [sum_comm]
  have e (q : rows (Other o) S) :
      ∑ p : rows (Fin 3) S, f (move (liftPair o q.val) (move p.val x)) =
      ∑ p : rows (Fin 3) S, f (move p.val x) := by
    let a : rows (Fin 3) S := ⟨_,lift_on q.property⟩
    exact Fintype.sum_equiv (Equiv.mulRight a) _ _ fun _ => rfl
  rw [sum_congr (s₁ := (univ : Finset (rows (Other o) S))) rfl (fun q _ => e q)]
  simp [mul_div_cancel_left₀, Fintype.card_ne_zero]

/-- Apply omission before absorption. Symmetry across the old block and tail
is required only for the original form. -/
theorem project_two_bank (o : Fin 3) (ha : Diag A f) (hs : S ⊆ A) {j : T} (hj : j ∈ A) :
    project (insert j S) f = projectTwo o (insert j S) (project S f) := by
  rw [omit_bank o ha (insert_subset hj hs),omit_bank o ha hs,two_absorb o (subset_insert _ _)]

private def slice (o : Fin 3) (x : Word d T) (y : Word (fun i : Other o => d i.val) T) :
    Word d T := fun i => if h : i ≠ o then y ⟨i,h⟩ else x i

private theorem two_coset (o : Fin 3) (hf : Sym S f) {j : T} (hj : j ∉ S) (x : Word d T) :
    projectTwo o (insert j S) f x * (S.card + 1 : ℂ)^2 =
      ∑ I : Finset (Other o), ∑ s : I → S, f (move (liftPair o (picks I s j)) x) := by
  let y : Word (fun i : Other o => d i.val) T := fun i => x i.val
  have e (p : Other o → Perm T) (z : Word (fun i : Other o => d i.val) T) :
      slice o x (move p z) = move (liftPair o p) (slice o x z) := by
    funext i k
    by_cases hi : i ≠ o <;> simp [slice,move,liftPair,hi]
  have h : Sym S (fun z => f (slice o x z)) := by
    intro p hp z
    dsimp only
    rw [e,hf _ (lift_on hp)]
  have he : slice o x y = x := by
    funext i
    by_cases hi : i ≠ o <;> simp [slice,y,hi]
  have hc := coset hj h y
  simp only [project, e, he, other_card] at hc
  unfold projectTwo
  exact hc

private def inclusion (o : Fin 3) : Other o ↪ Fin 3 := ⟨Subtype.val,Subtype.val_injective⟩

private theorem lifted_bound (o : Fin 3) {R : Finset T} (h : Disjoint S R) (hr : Diag R f)
    (I : Finset (Other o)) (s : I → S) :
    -(cut d (I.map (inclusion o)) : ℝ) * energy f ≤
      ∑ j : R, pair f (fun x => f (move (liftPair o (picks I s j.val)) x)) := by
  let t : ↥(I.map (inclusion o)) → S := fun i =>
    s ⟨⟨i.val,by
      obtain ⟨k,_,hk⟩ := mem_map.mp i.property
      rw [← hk]; exact k.property⟩,by
      obtain ⟨k,hk,hki⟩ := mem_map.mp i.property
      convert hk using 1
      exact Subtype.ext hki.symm⟩
  have he (j : T) : liftPair o (picks I s j) = picks (I.map (inclusion o)) t j := by
    funext i
    by_cases hi : i ≠ o
    · have iff : i ∈ I.map (inclusion o) ↔ (⟨i,hi⟩ : Other o) ∈ I := by
        exact mem_map' (inclusion o) (a := ⟨i,hi⟩) (s := I)
      by_cases hm : (⟨i,hi⟩ : Other o) ∈ I
      · simp [liftPair,picks,hi,iff.mpr hm,hm,t]
      · simp [liftPair,picks,hi,mt iff.mp hm,hm]
    · have hm : i ∉ I.map (inclusion o) := by
        rintro h
        obtain ⟨k,_,rfl⟩ := mem_map.mp h
        exact hi k.property
      simp [liftPair,picks,hi,hm]
  simp_rw [he]
  exact regroup_bound _ t h hr

def twoCost (d : Fin 3 → ℕ) (o : Fin 3) (a : ℕ) : ℕ :=
  a * (∑ i : Other o, d i.val) + a^2 * d o

private theorem two_cost_bound (d : Fin 3 → ℕ) (o : Fin 3) (a : ℕ) :
    ∑ I ∈ (univ : Finset (Finset (Other o))).erase ∅,
      a^I.card * cut d (I.map (inclusion o)) ≤ twoCost d o a := by
  let U : Finset (Other o) := univ
  have hc : U.card = 2 := (card_univ.trans (other_card o))
  have hu : U ∈ (univ : Finset (Finset (Other o))).erase ∅ := by
    exact mem_erase.mpr ⟨by intro h; simp [h] at hc,mem_univ _⟩
  have he : ((univ : Finset (Finset (Other o))).erase ∅).erase U =
      univ.image (fun i : Other o => ({i} : Finset (Other o))) := by
    ext I
    simp only [mem_erase,mem_univ,and_true,mem_image,true_and]
    constructor
    · rintro ⟨h1,h2⟩
      have := card_lt_card (ssubset_univ_iff.mpr h1)
      change I.card < U.card at this
      have h := card_ne_zero.mpr (ne_empty_iff_nonempty.mp h2)
      obtain ⟨i,hi⟩ := card_eq_one.mp (show I.card = 1 by omega)
      exact ⟨i,hi.symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨fun h => by rw [← h,card_singleton] at hc; contradiction,by simp⟩
  have hc' : (U.map (inclusion o))ᶜ = {o} := by
    ext i
    simp [U,mem_map,inclusion]
  rw [← sum_erase_add _ _ hu,he,sum_image (by intro i _ j _ e; simpa using e),twoCost,
    mul_sum,hc]
  apply Nat.add_le_add
  · refine sum_le_sum fun i _ => ?_
    rw [card_singleton,pow_one]
    exact Nat.mul_le_mul_left _ ((min_le_left _ _).trans (by simp [inclusion]))
  · exact Nat.mul_le_mul_left _ ((min_le_right _ _).trans (by rw [hc',prod_singleton]))

private theorem two_coset_energy (o : Fin 3) (ha : Diag A f) (hs : S ⊆ A)
    {j : T} (hj : j ∈ A) (hn : j ∉ S) :
    energy (project (insert j S) f) * (S.card + 1 : ℝ)^2 =
      ∑ I : Finset (Other o), ∑ s : I → S,
        pair (project S f) (fun x => project S f (move (liftPair o (picks I s j)) x)) := by
  let g := project S f
  have eq : energy (project (insert j S) f) = pair g (projectTwo o (insert j S) g) := by
    rw [← project_two_bank o ha hs hj]
    change _ = pair (project S f) _
    rw [← project_absorb (subset_insert j S) f, project_energy]
  rw [eq]
  have e : pair g (fun x => projectTwo o (insert j S) g x * (S.card + 1 : ℂ)^2) =
      pair g (projectTwo o (insert j S) g) * (S.card + 1 : ℝ)^2 := by
    let a : ℝ := (S.card + 1 : ℝ)^2
    have he : (S.card + 1 : ℂ)^2 = a := by simp [a]
    simp only [pair,dot,he,mul_right_comm _ (a : ℂ) _,← sum_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rfl
  rw [← e]
  unfold g
  simp_rw [two_coset o (project_sym S f) hn,pair_sum]

/-- The two single-swap costs use their respective dimensions. The paired
swaps cost the omitted dimension, even for different head positions. -/
theorem two_bank_tail_average (o : Fin 3) (ha : Diag A f) (hs : S ⊆ A) :
    ((A \ S).card - (twoCost d o S.card : ℝ)) * energy (project S f) ≤
      (∑ j : ↥(A \ S), energy (project (insert j.val S) f)) * (S.card + 1 : ℝ)^2 := by
  let R := A \ S
  have dis : Disjoint S R := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have dr := (ha.mono (show R ⊆ A from sdiff_subset)).project dis
  rw [sum_mul]
  have e (j : R) := two_coset_energy o ha hs (mem_sdiff.mp j.property).1 (mem_sdiff.mp j.property).2
  simp_rw [e]
  rw [sum_comm, ← sum_erase_add _ _ (mem_univ (∅ : Finset (Other o)))]
  have e0 (j : R) (s : (↥(∅ : Finset (Other o))) → S) :
      pair (project S f) (fun x => project S f (move (liftPair o (picks ∅ s j.val)) x)) =
        energy (project S f) := by
    have eq : liftPair o (picks ∅ s j.val) = 1 := by funext i; simp [liftPair,picks]
    rw [eq]; rfl
  simp_rw [e0]
  have he : (∑ _j : R, ∑ _s : (↥(∅ : Finset (Other o))) → S, energy (project S f)) =
      R.card * energy (project S f) := by simp
  rw [he,sub_mul,sub_eq_neg_add]
  apply add_le_add_left
  rw [← neg_mul]
  refine le_trans (mul_le_mul_of_nonneg_right
    (neg_le_neg (Nat.cast_le.mpr (two_cost_bound d o S.card))) (energy_nonneg _)) ?_
  rw [neg_mul,Nat.cast_sum,sum_mul,← sum_neg_distrib]
  refine sum_le_sum fun I _ => ?_
  rw [sum_comm]
  have lb := sum_le_sum (s := univ) (fun s : I → S => fun _ => lifted_bound o dis dr I s)
  apply le_trans _ lb
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

theorem two_bank_grow (o : Fin 3) (ha : Diag A f) (hs : S ⊆ A) (hn : project S f ≠ 0)
    (hp : S.card + twoCost d o S.card < A.card) :
    ∃ j ∈ A, j ∉ S ∧ project (insert j S) f ≠ 0 := by
  have av := two_bank_tail_average o ha hs
  have lt : twoCost d o S.card < (A \ S).card := by rw [card_sdiff_of_subset hs]; omega
  have pos := mul_pos (sub_pos.mpr (show (twoCost d o S.card : ℝ) < (A \ S).card by
    exact_mod_cast lt)) (energy_pos hn)
  by_contra! h
  have vanish (j : ↥(A \ S)) : project (insert j.val S) f = 0 :=
    h _ (mem_sdiff.mp j.property).1 (mem_sdiff.mp j.property).2
  simp [vanish] at av
  exact pos.not_ge av

/-- Equation (5), with the three individual dimensions and arbitrary inactive slots. -/
theorem two_bank_cluster (o : Fin 3) (ha : Diag A f) (hn : f ≠ 0) (a : ℕ)
    (hp : a * (1 + ∑ i : Other o, d i.val) + a^2 * d o < A.card) :
    ∃ S ⊆ A, S.card = a + 1 ∧ project S f ≠ 0 := by
  induction a with
  | zero =>
    obtain ⟨j,hj,_,hne⟩ := two_bank_grow o ha (empty_subset _) (by rwa [project_empty])
      (by simpa [twoCost] using hp)
    exact ⟨_,insert_subset hj (empty_subset _), by simp,hne⟩
  | succ a ih =>
    obtain ⟨S,hs,eq,ne⟩ := ih (lt_of_le_of_lt (by gcongr <;> omega) hp)
    obtain ⟨j,hj,hjs,hne⟩ := two_bank_grow o ha hs ne (by
      rw [eq,twoCost]; linarith)
    exact ⟨_,insert_subset hj hs, by rw [card_insert_of_notMem hjs,eq],hne⟩

/-- The asymmetric form of (5), with separate upper bounds for all banks. -/
theorem two_bank_heights {o b c : Fin 3} (hb : b ≠ o) (hc : c ≠ o) (hbc : b ≠ c)
    {H₁ H₂ H₃ : ℕ} (h₁ : d o ≤ H₁) (h₂ : d b ≤ H₂) (h₃ : d c ≤ H₃)
    (ha : Diag A f) (hn : f ≠ 0) (a : ℕ)
    (hp : a * (1 + H₂ + H₃) + a^2 * H₁ < A.card) :
    ∃ S ⊆ A, S.card = a + 1 ∧ project S f ≠ 0 := by
  let j : Other o := ⟨b,hb⟩
  let k : Other o := ⟨c,hc⟩
  have ne : j ≠ k := fun he => hbc (congrArg Subtype.val he)
  have he : (univ : Finset (Other o)) = {j,k} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [ne]
  refine two_bank_cluster o ha hn a (lt_of_le_of_lt ?_ hp)
  rw [he,sum_insert (by simpa using ne),sum_singleton,← add_assoc]
  change a * (1 + d b + d c) + a^2 * d o ≤ _
  gcongr

theorem two_bank_bounded (o : Fin 3) {D H : ℕ} (hd : ∀ i, i ≠ o → d i ≤ D) (ho : d o ≤ H)
    (ha : Diag A f) (hn : f ≠ 0) (a : ℕ)
    (hp : a * (1 + 2 * D) + a^2 * H < A.card) :
    ∃ S ⊆ A, S.card = a + 1 ∧ project S f ≠ 0 := by
  have h : ∑ i : Other o, d i.val ≤ 2 * D := by
    simpa [other_card] using sum_le_sum (s := univ) (fun i (_ : i ∈ (univ : Finset (Other o))) =>
      hd i.val i.property)
  exact two_bank_cluster o ha hn a (lt_of_le_of_lt (by gcongr) hp)

variable {D r k : ℕ}

/-- The residual integer budget needs neither a degree cap nor a rank cap. -/
theorem two_bank_cover (hD : 0 < D) (hd : ∀ i, d i ≤ D)
    (ha : Diag A f) (hn : f ≠ 0) (budget : 16 * D * A.card ≤ r^2) :
    ∃ L, Cover A L ∧ L.length ≤ r ∧ projections L f ≠ 0 := by
  induction r generalizing A f with
  | zero =>
    have e : A = ∅ := by
      by_contra h
      have := card_pos.mpr (ne_empty_iff_nonempty.mp h)
      have : 0 < 16 * D * A.card := by positivity
      omega
    subst A; exact ⟨[],.nil,le_rfl,hn⟩
  | succ r ih =>
    by_cases h : A = ∅
    · subst A; exact ⟨[],.nil,Nat.zero_le _,hn⟩
    have pos := card_pos.mpr (ne_empty_iff_nonempty.mp h)
    let a := (2 * A.card - 1) / (r+1)
    have low : a * (r+1) < 2 * A.card :=
      lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
    have high : 2 * A.card ≤ (a+1) * (r+1) := by
      have h' := Nat.mod_add_div (2 * A.card - 1) (r+1)
      have := Nat.mod_lt (2 * A.card - 1) (by omega : 0 < r+1)
      change _ + (r+1) * a = _ at h'
      rw [show (a+1)*(r+1) = (r+1)*a + (r+1) by ring]
      omega
    have lt : 4 * D * a^2 < A.card :=
      admissible (t := 0) (M := 4 * D) (by convert budget using 1; ring) low
    have ok : a * (1 + 2 * D) + a^2 * D < A.card := by
      by_cases ha0 : a = 0
      · simpa [ha0] using pos
      have ha1 : a ≤ a^2 := by nlinarith
      nlinarith [Nat.mul_le_mul_left D ha1, Nat.le_mul_of_pos_left a hD]
    obtain ⟨S,hs,eq,ne⟩ := two_bank_bounded 0 (fun i _ => hd i) (hd 0) ha hn a ok
    have dis : Disjoint S (A \ S) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    obtain ⟨L,hL,hc,hne⟩ := ih ((ha.mono sdiff_subset).project dis) ne (by
      rw [card_sdiff_of_subset hs,eq]
      have hm := card_le_card hs
      rw [eq] at hm
      simpa using residual (t := 0) (M := 16 * D) pos hm (by simpa using budget) high)
    exact ⟨S::L,.cons hs hL,Nat.succ_le_succ hc,hne⟩

theorem three_tensor_sixteen (d : Fin 3 → ℕ) (hD : 0 < D) (hd : ∀ i, d i ≤ D)
    (budget : 16 * D * k ≤ r^2) : NoEquation d r k := by
  intro p h
  obtain ⟨f,hf,e⟩ := polarization p h.1
  by_cases hn : f = 0
  · apply MvPolynomial.funext
    intro v
    rw [← e,hn]
    simp [diagonal,ml]
  obtain ⟨_,hc,hl,ne⟩ := two_bank_cover (r := r) hD hd hf hn (by simpa using budget)
  obtain ⟨z,v,hv⟩ := partition_witness hc hf ne hl
  exact (hv ((e _).trans ((closure_iff p).mp h.2 z v))).elim

end SecantDegree
