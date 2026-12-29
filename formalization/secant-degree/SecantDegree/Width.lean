import SecantDegree.TwoBank

/-! A finite straightening argument for the three-width obstruction. -/
noncomputable section
namespace SecantDegree
open Finset Equiv
open scoped Classical ComplexConjugate

variable {T : Type}

/-- Permutations within each color, supported on the active set. -/
def cells (A : Finset T) (c : T → ℕ) : Subgroup (Perm T) where
  carrier := {p | On A p ∧ ∀ j, c (p j) = c j}
  one_mem' := ⟨fun _ _ => rfl,fun _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨fun j hj => by rw [Perm.mul_apply,hb _ hj,ha _ hj],
      fun j => by rw [Perm.mul_apply,ha',hb']⟩
  inv_mem' := by
    rintro a ⟨ha,h⟩
    exact ⟨fun j hj => Perm.inv_eq_iff_eq.mpr (ha j hj).symm,
      fun j => by simpa using (h (a⁻¹ j)).symm⟩

abbrev onSet (A : Finset T) := cells A (fun _ => 0)

def Palette (A : Finset T) (w : ℕ) (c : T → ℕ) := ∀ j ∈ A, c j < w

theorem swap_mem_cells {A : Finset T} {c : T → ℕ} {j k : T}
    (hj : j ∈ A) (hk : k ∈ A) (he : c j = c k) : swap j k ∈ cells A c := by
  refine ⟨fun i hi => swap_apply_of_ne_of_ne (by rintro rfl; contradiction)
    (by rintro rfl; contradiction),fun i => ?_⟩
  by_cases a : i = j
  · rw [a,swap_apply_left,he]
  by_cases b : i = k
  · rw [b,swap_apply_right,he]
  rw [swap_apply_of_ne_of_ne a b]

variable [Fintype T] {A : Finset T} {w : ℕ}

def parity (p : Perm T) : ℂ := ((Perm.sign p : ℤˣ) : ℤ)

theorem parity_mul (p q : Perm T) : parity (p*q) = parity p * parity q := by
  simp [parity]

theorem parity_swap {j k : T} (h : j ≠ k) : parity (swap j k) = -1 := by
  simp [parity,Perm.sign_swap h]

private def key (p : Perm T) : Lex (Fin (Fintype.card T) → Fin (Fintype.card T)) :=
  let e := Fintype.equivFin T
  toLex (fun j => e (p (e.symm j)))

private def before (i j : T) := Fintype.equivFin T i < Fintype.equivFin T j

private theorem first_moved {p : Perm T} (hp : p ≠ 1) :
    ∃ i, before i (p i) ∧ ∀ j, before j i → p j = j := by
  have hn : (univ.filter fun i => p i ≠ i).Nonempty := by
    by_contra h
    apply hp; ext i
    by_contra e
    exact h ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  obtain ⟨i,hi,h⟩ := exists_min_image _ (Fintype.equivFin T) hn
  have fix (j) (hj : before j i) : p j = j := by
    by_contra he
    exact not_le.mpr hj (h _ (mem_filter.mpr ⟨mem_univ _,he⟩))
  refine ⟨i,?_,fix⟩
  rcases lt_trichotomy (Fintype.equivFin T i) (Fintype.equivFin T (p i)) with l | e | g
  · exact l
  · exact ((mem_filter.mp hi).2 ((Fintype.equivFin T).injective e.symm)).elim
  · exact ((mem_filter.mp hi).2 (p.injective (fix _ g))).elim

private theorem key_lt {p q : Perm T} {i : T} (e : ∀ j, before j i → p j = q j)
    (h : before (p i) (q i)) : key p < key q := by
  let a := Fintype.equivFin T
  refine ⟨a i,fun j hj => congrArg a (e (a.symm j) ?_),?_⟩
  · change a (a.symm j) < a i
    rwa [apply_symm_apply]
  · change a (p (a.symm (a i))) < a (q (a.symm (a i)))
    rwa [symm_apply_apply]

private def falling (p : Perm T) (S : Finset T) :=
  ∀ i ∈ S, ∀ j ∈ S, before i j → before (p j) (p i)

private theorem sym_pivot {g : Perm T → ℂ}
    (hg : ∀ S ⊆ A, w < S.card → ∀ p : Perm T, ∑ q : onSet S, g (p*q.val) = 0)
    {p : Perm T} (hp : g p ≠ 0) (hm : ∀ q, g q ≠ 0 → key p ≤ key q)
    (S : Finset T) (hs : S ⊆ A) (hf : falling p S) : S.card ≤ w := by
  by_contra! h
  have hz := hg S hs h p
  rw [sum_eq_single (1 : onSet S)] at hz
  · exact hp (by simpa using hz)
  · intro q _ hq
    obtain ⟨i,hi,hfix⟩ := first_moved (p := q.val) (fun e => hq (Subtype.ext e))
    have his : i ∈ S := by
      by_contra he
      rw [q.property.1 _ he] at hi
      exact lt_irrefl _ hi
    have hl : key (p*q.val) < key p := key_lt (i := i)
      (fun j hj => congrArg p (hfix j hj)) (hf _ his _ (On.mem q.property.1 his) hi)
    exact by_contra fun ne => hl.not_ge (hm _ ne)
  · simp

/-- Longest decreasing subsequence ending at each slot gives increasing colors. -/
private theorem color_pivot (p : Perm T)
    (h : ∀ S ⊆ A, falling p S → S.card ≤ w) :
    ∃ c, Palette A w c ∧ ∀ q : Perm T, q ∈ cells A c → q ≠ 1 → key p < key (p*q) := by
  let chains (i : T) := A.powerset.filter fun S =>
    falling p S ∧ ∀ j ∈ S, before j i ∧ before (p i) (p j)
  have non (i) : (chains i).Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [falling]⟩⟩
  choose L hL hmax using fun i => exists_max_image _ card (non i)
  have step (i) (hi : i ∈ A) :
      insert i (L i) ⊆ A ∧ falling p (insert i (L i)) ∧ (insert i (L i)).card = (L i).card + 1 := by
    obtain ⟨hsub,hf,hb⟩ := mem_filter.mp (hL i)
    refine ⟨insert_subset hi (mem_powerset.mp hsub),?_,card_insert_of_notMem
      (fun hh => lt_irrefl _ (hb i hh).1)⟩
    intro j hj k hk he
    rcases mem_insert.mp hj with rfl | hj <;> rcases mem_insert.mp hk with rfl | hk
    · exact (lt_irrefl _ he).elim
    · exact (lt_asymm he (hb k hk).1).elim
    · exact (hb j hj).2
    · exact hf _ hj _ hk he
  refine ⟨fun i => (L i).card,fun i hi => ?_,fun q hq hn => ?_⟩
  · obtain ⟨hs,hf,he⟩ := step i hi
    have := h _ hs hf
    rw [he] at this
    exact this
  obtain ⟨i,hi,hfix⟩ := first_moved hn
  have his : i ∈ A := by
    by_contra he
    rw [hq.1 _ he] at hi
    exact lt_irrefl _ hi
  refine key_lt (i := i) (fun j hj => congrArg p (hfix j hj).symm) ?_
  change before (p i) (p (q i))
  by_contra he
  have down : before (p (q i)) (p i) := lt_of_le_of_ne (le_of_not_gt he)
    (fun h => ne_of_lt hi (congrArg (Fintype.equivFin T)
      (p.injective ((Fintype.equivFin T).injective h)).symm))
  obtain ⟨hs,hf,eq⟩ := step i his
  have hx : insert i (L i) ∈ chains (q i) := by
    refine mem_filter.mpr ⟨mem_powerset.mpr hs,hf,fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact ⟨hi,down⟩
    obtain ⟨h1,h2⟩ := (mem_filter.mp (hL i)).2.2 _ hj
    exact ⟨lt_trans h1 hi,lt_trans down h2⟩
  have le := hmax _ _ hx
  rw [eq,show (L (q i)).card = (L i).card from hq.2 i] at le
  exact Nat.not_succ_le_self _ le

private def flag (A : Finset T) (c : T → ℕ) (p q : Perm T) :=
  if p⁻¹*q ∈ cells A c then parity (p⁻¹*q) else 0

private theorem flag_narrow {c : T → ℕ} (hc : Palette A w c) (S : Finset T)
    (hs : S ⊆ A) (hw : w < S.card) (p z : Perm T) :
    ∑ q : onSet S, flag A c p (z*q.val) = 0 := by
  let col : S → Fin w := fun i => ⟨_,hc _ (hs i.property)⟩
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt col (by simpa using hw)
  let t : onSet S := ⟨swap i.val j.val,swap_mem_cells i.property j.property rfl⟩
  have ht : t.val ∈ cells A c := swap_mem_cells (hs i.property) (hs j.property) (congrArg Fin.val he)
  have heq : ∑ q : onSet S, flag A c p (z*q.val) =
      ∑ q : onSet S, -flag A c p (z*q.val) := by
    refine Fintype.sum_equiv (Equiv.mulRight t) _ _ fun q => ?_
    change _ = -flag A c p (z * (q.val * t.val))
    rw [← mul_assoc]
    unfold flag
    rw [← mul_assoc p⁻¹ _ t.val, (cells A c).mul_mem_cancel_right ht,parity_mul _ t.val,
      show parity t.val = -1 from parity_swap (fun e => hij (Subtype.ext e))]
    split <;> simp
  rw [sum_neg_distrib] at heq
  apply (mul_eq_zero.mp (show (2 : ℂ) * _ = 0 from (two_mul _).trans (eq_neg_iff_add_eq_zero.mp heq))).resolve_left
  norm_num

private theorem flag_pair (A : Finset T) (c : T → ℕ) (p : Perm T) (b : Perm T → ℂ) :
    ∑ q : Perm T, flag A c p q * b q =
      ∑ q : cells A c, parity q.val * b (p*q.val) := by
  rw [← Equiv.sum_comp (Equiv.mulLeft p) (fun q => flag A c p q * b q)]
  simp only [Equiv.coe_mulLeft,flag,inv_mul_cancel_left,ite_mul,zero_mul,← sum_filter]
  refine sum_bij' (fun q h => ⟨q,(mem_filter.mp h).2⟩) (fun q _ => q.val)
    (fun _ _ => mem_univ _) (fun q _ => mem_filter.mpr ⟨mem_univ _,q.property⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Eliminate the least nonzero permutation by subtracting a signed coset.
The coset itself is killed by every oversized symmetrizer. -/
private theorem straightening (b : Perm T → ℂ)
    (hb : ∀ c, Palette A w c → ∀ p : Perm T, ∑ q : cells A c, parity q.val * b (p*q.val) = 0)
    (U : Finset (Perm T)) (g : Perm T → ℂ)
    (hu : ∀ p, g p ≠ 0 → ∀ q, key p ≤ key q → q ∈ U)
    (hg : ∀ S ⊆ A, w < S.card → ∀ p : Perm T, ∑ q : onSet S, g (p*q.val) = 0) :
    ∑ p, g p * b p = 0 := by
  induction U using Finset.strongInductionOn generalizing g with
  | _ U ih =>
    by_cases hn : (univ.filter fun p => g p ≠ 0).Nonempty
    · obtain ⟨p,hp,hm⟩ := exists_min_image _ key hn
      have ne := (mem_filter.mp hp).2
      have low (q) (hq : g q ≠ 0) := hm _ (mem_filter.mpr ⟨mem_univ _,hq⟩)
      obtain ⟨c,hc,inc⟩ := color_pivot p (sym_pivot hg ne low)
      let r := fun q => g q - g p * flag A c p q
      have hr (q) (hq : r q ≠ 0) : key p < key q := by
        by_cases eq : q = p
        · subst q; simp only [r,flag,inv_mul_cancel,Subgroup.one_mem,ite_true] at hq; simp [parity] at hq
        have hne : p⁻¹*q ≠ 1 := by simpa [inv_mul_eq_one,eq_comm] using eq
        by_cases h : p⁻¹*q ∈ cells A c
        · simpa using inc _ h hne
        have l := low q (by simpa [r,flag,h] using hq)
        exact lt_of_le_of_ne l (fun e => eq (by
          ext i
          have ht := congrFun (congrArg ofLex e) ((Fintype.equivFin T) i)
          simpa [key] using ht.symm))
      have z := ih (U.erase p) (erase_ssubset (hu p ne p le_rfl)) r
        (fun q hq z hz => mem_erase.mpr ⟨fun e => by
          subst z; exact (hr q hq).not_ge hz, hu p ne z ((hr _ hq).le.trans hz)⟩)
        (by
          intro S hs hw z
          simp only [r,sum_sub_distrib,← mul_sum,hg _ hs hw,flag_narrow hc _ hs hw,mul_zero,
            sub_zero])
      simp only [r,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,flag_pair,hb c hc,mul_zero,
        sub_zero] at z
      exact z
    · exact sum_eq_zero fun p _ => by
        rw [show g p = 0 from by_contra fun hp => hn ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩,zero_mul]

theorem alternating_test (g : Perm T → ℂ) (hn : g ≠ 0)
    (hg : ∀ S ⊆ A, w < S.card → ∀ p : Perm T, ∑ q : onSet S, g (p*q.val) = 0) :
    ∃ c, Palette A w c ∧ ∃ p : Perm T, ∑ q : cells A c, parity q.val * g (p*q.val) ≠ 0 := by
  by_contra! h
  have z := straightening g h univ (fun p => conj (g p)) (fun _ _ _ _ => mem_univ _)
    (fun S hs hw p => by rw [← map_sum,hg _ hs hw,map_zero])
  have e := energy_pos hn
  simp only [energy,dot,mul_comm (g _) _,z,Complex.zero_re,lt_self_iff_false] at e


variable {d : Fin 3 → ℕ} {f : Form d T}

def bank (i : Fin 3) (q : Perm T) : Fin 3 → Perm T := fun j => if j = i then q else 1

omit [Fintype T] in
theorem bank_mul (i : Fin 3) (p q : Perm T) : bank i (p*q) = bank i p * bank i q := by
  funext j
  by_cases h : j = i <;> simp [bank,h]

def bankSum (i : Fin 3) (G : Subgroup (Perm T)) (f : Form d T) (x : Word d T) :=
  ∑ q : G, f (move (bank i q.val) x)

private def alt (i : Fin 3) (A : Finset T) (c : T → ℕ) (f : Form d T) (x : Word d T) :=
  ∑ q : cells A c, parity q.val * f (move (bank i q.val) x)

def Narrow (i : Fin 3) (A : Finset T) (w : ℕ) (f : Form d T) :=
  ∀ S ⊆ A, w < S.card → bankSum i (onSet S) f = 0

private theorem alt_survives {i : Fin 3} (h : Narrow i A w f) (hn : f ≠ 0) :
    ∃ c, Palette A w c ∧ alt i A c f ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  let g (p : Perm T) := f (move (bank i p) x)
  have hg : g ≠ 0 := by
    intro hz
    have e : bank i (1 : Perm T) = 1 := by funext j; simp [bank]
    have := congrFun hz 1
    unfold g at this
    rw [e] at this
    exact hx this
  obtain ⟨c,hc,p,hp⟩ := alternating_test g hg (A := A) (w := w) (by
    intro S hs hw p
    simp only [g,bank_mul,move_mul]
    exact congrFun (h S hs hw) (move (bank i p) x))
  simp only [g,bank_mul,move_mul] at hp
  exact ⟨c,hc,fun e => hp (congrFun e (move (bank i p) x))⟩

private theorem alt_narrow {i j : Fin 3} (hne : i ≠ j) (c : T → ℕ) (h : Narrow i A w f) :
    Narrow i A w (alt j A c f) := by
  intro S hs hw
  funext x
  unfold bankSum alt
  rw [sum_comm]
  apply sum_eq_zero
  intro q _
  have comm (p : Perm T) : bank i p * bank j q.val = bank j q.val * bank i p := by
    funext k
    by_cases hk : k = i
    · simp [bank,hk,hne]
    · simp [bank,hk]
  simp_rw [← move_mul,comm,move_mul,← mul_sum]
  exact mul_eq_zero_of_right _ (congrFun (h _ hs hw) (move (bank j q.val) x))

private theorem flip_sum {c : T → ℕ} {j k : T} (hj : j ∈ A) (hk : k ∈ A)
    (he : c j = c k) (hne : j ≠ k) (g : Perm T → ℂ) :
    ∑ p : cells A c, parity p.val * g p.val =
    -(∑ p : cells A c, parity p.val * g (p.val * swap j k)) := by
  let s : cells A c := ⟨_,swap_mem_cells hj hk he⟩
  rw [← sum_neg_distrib]
  refine (Fintype.sum_equiv (Equiv.mulRight s) _ _ fun p => ?_).symm
  change _ = parity (p.val * swap j k) * g (p.val * swap j k)
  rw [parity_mul,parity_swap hne]
  ring

/-- Three independent width caps force a diagonal invariant into at most w³ slots. -/
theorem three_width (ha : Diag A f) (hn : f ≠ 0) (h : ∀ i, Narrow i A w f) :
    A.card ≤ w^3 := by
  obtain ⟨a,ha',na⟩ := alt_survives (h 0) hn
  obtain ⟨b,hb,nb⟩ := alt_survives (alt_narrow (by decide : (1 : Fin 3) ≠ 0) a (h 1)) na
  obtain ⟨c,hc,nc⟩ := alt_survives (alt_narrow (by decide : (2 : Fin 3) ≠ 1) b
    (alt_narrow (by decide : (2 : Fin 3) ≠ 0) a (h 2))) nb
  by_contra! hlt
  let code : A → Fin w × Fin w × Fin w := fun i =>
    (⟨_,ha' _ i.property⟩,⟨_,hb _ i.property⟩,⟨_,hc _ i.property⟩)
  obtain ⟨j,k,hjk,e⟩ := Fintype.exists_ne_map_eq_of_card_lt code
    (by simpa [pow_succ,mul_assoc] using hlt)
  have ne : j.val ≠ k.val := fun h => hjk (Subtype.ext h)
  let t := swap j.val k.val
  have ht : On A t := (swap_mem_cells (c := fun _ => 0) j.property k.property rfl).1
  have fa := flip_sum j.property k.property (c := a) (congrArg (fun u => u.1.val) e) ne
  have fb := flip_sum j.property k.property (c := b) (congrArg (fun u => u.2.1.val) e) ne
  have fc := flip_sum j.property k.property (c := c) (congrArg (fun u => u.2.2.val) e) ne
  apply nc
  funext x
  let val (r q p : Perm T) := f (move (bank 0 p) (move (bank 1 q) (move (bank 2 r) x)))
  have ev (r q p : Perm T) : val (r*t) (q*t) (p*t) = val r q p := by
    unfold val
    rw [← ha t ht (move (bank 0 p) _)]
    apply congrArg f
    funext i l
    fin_cases i <;> simp [move,bank]
  let z := alt 2 A c (alt 1 A b (alt 0 A a f)) x
  have hz : z = -z := by
    refine (fc (fun r => ∑ q : cells A b, parity q.val *
      ∑ p : cells A a, parity p.val * val r q.val p.val)).trans ?_
    apply congrArg Neg.neg
    unfold z alt
    refine sum_congr rfl fun r _ => congrArg (parity r.val * ·) ?_
    refine (fb (fun q => ∑ p : cells A a, parity p.val * val (r.val*t) q p.val)).trans ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_neg, fa (val (r.val*t) (q.val*t)),neg_neg]
    exact congrArg (parity q.val * ·) (sum_congr rfl fun p _ =>
      congrArg (parity p.val * ·) (ev r.val q.val p.val))
  exact (mul_eq_zero.mp (show (2 : ℂ) * z = 0 from
    (two_mul _).trans (eq_neg_iff_add_eq_zero.mp hz))).resolve_left (by norm_num)

end SecantDegree
