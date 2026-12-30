import SecantCubic.CubicCover
import SecantDegree.ThreeTensor

/-!
# A finite small-height bound for all cubic formats

Separate the three positions, grow a block in the ordinary tensor, then polarize
each slot by subset sums. There are at most eight choices on a slot. A large
monochromatic subblock survives the full color symmetrizer.
-/

noncomputable section
namespace SecantCubic
open Finset Equiv SecantDegree
open scoped Classical ComplexConjugate

namespace SmallHeight

variable {κ : CubicFormat} {D : κ.Color → ℕ} {T : Type}

abbrev Site (κ : CubicFormat) := Σ c : κ.Color, Fin (κ.mult c)
abbrev Pick (κ : CubicFormat) := (c : κ.Color) → Fin (κ.mult c) → Fin (κ.mult c)
abbrev Input (κ : CubicFormat) (D : κ.Color → ℕ) :=
  (c : κ.Color) → Fin (κ.mult c) → Fin (D c) → ℂ

theorem site_card (κ : CubicFormat) : Fintype.card (Site κ) = 3 := by
  simp [Site, Fintype.card_sigma, κ.sum_mult]

/-- If every cumulative sum vanishes, each exact support contributes zero. -/
private theorem exact_zero {X I : Type} [Fintype X] [DecidableEq I]
    (supp : X → Finset I) (F : X → ℂ)
    (hz : ∀ s, ∑ x : X, (if supp x ⊆ s then F x else 0) = 0)
    (s : Finset I) : ∑ x : X with supp x = s, F x = 0 := by
  refine Finset.strongInductionOn s ?_
  intro s ih
  let U := univ.filter (fun x => supp x ⊆ s)
  have hsum : ∑ x ∈ U, F x = 0 := by simpa [U, sum_filter] using hz s
  rw [← sum_fiberwise_of_maps_to (g := supp) (t := s.powerset)
    (fun x hx => mem_powerset.mpr (mem_filter.mp hx).2)] at hsum
  have e (t : Finset I) (ht : t ∈ s.powerset) :
      U.filter (fun x => supp x = t) = univ.filter (fun x => supp x = t) := by
    ext x
    simp only [U, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro h
    rw [h]
    exact mem_powerset.mp ht
  rw [sum_eq_single_of_mem s (mem_powerset_self s) (fun t ht hne => by
    rw [e t ht]
    exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht, hne⟩)),
    e s (mem_powerset_self s)] at hsum
  exact hsum

def pickSet (r : Pick κ) : Finset (Site κ) :=
  univ.image (fun i : Site κ => ⟨i.1, r i.1 i.2⟩)

private theorem subset_choice {X : Type} [Fintype X] (g : X → ℂ)
    (A : X → (c : κ.Color) → Fin (κ.mult c) → Fin (κ.mult c) → ℂ)
    (z : ℂ) (hne : z ≠ 0)
    (he : ∀ π : (c : κ.Color) → Perm (Fin (κ.mult c)),
      ∑ x, g x * ∏ c, ∏ j, A x c j (π c j) = z) :
    ∃ s : Finset (Site κ), ∑ x, g x *
      ∏ c, ∏ j, ∑ k, (if (⟨c,k⟩ : Site κ) ∈ s then A x c j k else 0) ≠ 0 := by
  let F (r : Pick κ) := ∑ x, g x * ∏ c, ∏ j, A x c j (r c j)
  by_contra! h
  have hz : ∀ s, ∑ r : Pick κ, (if pickSet r ⊆ s then F r else 0) = 0 := by
    intro s
    specialize h s
    simp_rw [Fintype.prod_sum, prod_ite_zero, mul_sum] at h
    rw [sum_comm] at h
    refine Eq.trans ?_ h
    refine sum_congr rfl fun r _ => ?_
    have iff1 : pickSet r ⊆ s ↔ ∀ c, ∀ j, (⟨c, r c j⟩ : Site κ) ∈ s := by
      simp [pickSet, image_subset_iff, Sigma.forall]
    by_cases hr : pickSet r ⊆ s
    · simp [hr, iff1.mp hr, F]
    · have hno := mt iff1.mpr hr
      push Not at hno
      obtain ⟨c,j,hj⟩ := hno
      rw [ite_eq_right hr]
      symm
      refine sum_eq_zero fun x _ => mul_eq_zero_of_right _ ?_
      exact prod_eq_zero (mem_univ c) (ite_eq_right (fun h => hj (h j (mem_univ j))))
  have hfull := exact_zero pickSet F hz univ
  let U := univ.filter (fun r : Pick κ => pickSet r = univ)
  have hpos : 0 < U.card := by
    refine card_pos.mpr ⟨fun _ => id, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    ext ⟨c,j⟩
    exact iff_of_true (mem_image.mpr ⟨⟨c,j⟩, mem_univ _, rfl⟩) (mem_univ _)
  have hall (r : Pick κ) (hr : r ∈ U) : F r = z := by
    have hs (c : κ.Color) : Function.Surjective (r c) := by
      intro j
      have hh : (⟨c,j⟩ : Site κ) ∈ pickSet r := by rw [(mem_filter.mp hr).2]; simp
      obtain ⟨⟨d,k⟩, _, eq⟩ := mem_image.mp hh
      cases eq
      exact ⟨k, rfl⟩
    exact he (fun c => Equiv.ofBijective (r c)
      ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs c, rfl⟩))
  change ∑ r ∈ U, F r = 0 at hfull
  rw [sum_congr rfl hall, sum_const, nsmul_eq_mul] at hfull
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') hne hfull


variable [Fintype T] [DecidableEq T]

def raw (f : CubicForm κ D T) (v : T → Input κ D) : ℂ :=
  ∑ w, f w * ∏ t, ∏ c, ∏ j, v t c j (w c (t,j))

def mix (v : Input κ D) (s : Finset (Site κ)) : Input κ D :=
  fun c _ i => ∑ k, if (⟨c,k⟩ : Site κ) ∈ s then v c k i else 0

private def rearrange (π : (c : κ.Color) → Perm (T × Fin (κ.mult c))) :
    Perm (CubicWord κ D T) where
  toFun := moveCubicWord π
  invFun := moveCubicWord (fun c => (π c)⁻¹)
  left_inv := by intro w; funext c j; simp [moveCubicWord]
  right_inv := by intro w; funext c j; simp [moveCubicWord]

def Local (A : Finset T) (f : CubicForm κ D T) : Prop :=
  (∀ π : Perm T, On A π → ∀ w, f (moveCubicWord (slotPerm π) w) = f w) ∧
  (∀ τ : T → (c : κ.Color) → Perm (Fin (κ.mult c)), (∀ t ∉ A, ∀ c, τ t c = 1) →
    ∀ w, f (moveCubicWord (internalPerm τ) w) = f w)

omit [Fintype T] in
private theorem projected {A S : Finset T} {f : CubicForm κ D T} (hf : Local A f) :
    Local (A \ S) (cubicProject S f) := by
  have commute (π : (c : κ.Color) → Perm (T × Fin (κ.mult c)))
      (hfix : ∀ c t, t ∈ S → ∀ j, π c (t,j) = (t,j))
      (hinv : ∀ w, f (moveCubicWord π w) = f w) (w : CubicWord κ D T) :
      cubicProject S f (moveCubicWord π w) = cubicProject S f w := by
    unfold cubicProject
    congr 1
    refine sum_congr rfl fun σ _ => ?_
    have he : (fun c => π c * blockPerm S σ c) = fun c => blockPerm S σ c * π c := by
      funext c
      apply Perm.Disjoint.commute
      intro ⟨t,j⟩
      by_cases ht : t ∈ S
      · exact Or.inl (hfix c t ht j)
      · right; simp [blockPerm,ht]
    rw [moveCubicWord_mul, he, ← moveCubicWord_mul, hinv]
  constructor
  · intro π h
    exact commute _ (fun c t ht j => by
      simp [slotPerm, h t (by simp [ht])]) (hf.1 π fun t ht => h t (by simp [ht]))
  · intro τ h
    exact commute _ (fun c t ht j => by
      simp [internalPerm, h t (by simp [ht])]) (hf.2 τ fun t ht => h t (by simp [ht]))

variable {A : Finset T}

private theorem raw_mix {f : CubicForm κ D T} (hf : Local A f)
    {v : T → Input κ D} (hne : raw f v ≠ 0) (t : T) (ht : t ∈ A) :
    ∃ s, raw f (Function.update v t (mix (v t) s)) ≠ 0 := by
  let g (w : CubicWord κ D T) :=
    f w * ∏ u ∈ univ.erase t, ∏ c, ∏ j, v u c j (w c (u,j))
  let M (w : CubicWord κ D T) (c : κ.Color) (j k : Fin (κ.mult c)) := v t c k (w c (t,j))
  have he (π : (c : κ.Color) → Perm (Fin (κ.mult c))) :
      ∑ w, g w * ∏ c, ∏ j, M w c j (π c j) = raw f v := by
    let τ : T → (c : κ.Color) → Perm (Fin (κ.mult c)) := fun u c =>
      if u = t then (π c)⁻¹ else 1
    refine Fintype.sum_equiv (rearrange (internalPerm τ)) _ _ fun w => ?_
    change g w * _ = f (moveCubicWord (internalPerm τ) w) * _
    have hτ : ∀ u ∉ A, ∀ c, τ u c = 1 := fun u hu c =>
      ite_eq_right (show u ≠ t by rintro rfl; contradiction)
    rw [hf.2 τ hτ, ← prod_erase_mul _ _ (mem_univ t), ← mul_assoc]
    refine congrArg₂ (· * ·) (congrArg (f w * ·) ?_) ?_
    · refine prod_congr rfl fun u hu => ?_
      simp [rearrange, moveCubicWord, internalPerm, τ, (mem_erase.mp hu).1]
    · refine prod_congr rfl fun c _ => ?_
      rw [← Equiv.prod_comp (π c) (fun j => v t c j
        ((rearrange (internalPerm τ) w) c (t,j)))]
      simp [M, rearrange, moveCubicWord, internalPerm, τ]
  obtain ⟨s,hs⟩ := subset_choice g M _ hne he
  refine ⟨s, ?_⟩
  apply mt _ hs
  intro hz
  refine Eq.trans ?_ hz
  refine sum_congr rfl fun w _ => ?_
  rw [← prod_erase_mul _ _ (mem_univ t), ← mul_assoc]
  refine congrArg₂ (· * ·) (congrArg (f w * ·) ?_) ?_
  · refine prod_congr rfl fun u hu => ?_
    rw [Function.update_of_ne (mem_erase.mp hu).1]
  · rw [Function.update_self]
    rfl


private theorem mix_block {f : CubicForm κ D T} (hf : Local A f)
    {v : T → Input κ D} (hne : raw f v ≠ 0) (S : Finset T) (hSA : S ⊆ A) :
    ∃ (l : T → Finset (Site κ)) (u : T → Input κ D), raw f u ≠ 0 ∧
      (∀ t ∈ S, u t = mix (v t) (l t)) ∧ ∀ t ∉ S, u t = v t := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, v, hne, by simp, by simp⟩
  | @insert t S ht ih =>
    obtain ⟨l,u,hu,hin,hout⟩ := ih ((subset_insert _ _).trans hSA)
    obtain ⟨s,hs⟩ := raw_mix hf hu t (hSA (mem_insert_self ..))
    refine ⟨Function.update l t s, Function.update u t (mix (u t) s), hs, ?_, ?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · simp [hout _ ht]
      · have hat : a ≠ t := fun e => ht (e ▸ ha)
        simp [hat, hin a ha]
    · intro a ha
      simp only [mem_insert, not_or] at ha
      rw [Function.update_of_ne ha.1, hout a ha.2]

private theorem raw_project {f : CubicForm κ D T} {v : T → Input κ D} {S : Finset T}
    (hne : raw f v ≠ 0) (a : SymFactors κ D)
    (ha : ∀ t ∈ S, ∀ c j, v t c j = a c) :
    cubicProject S f ≠ 0 := by
  let G := (c : κ.Color) → Perm (↥S × Fin (κ.mult c))
  let g (w : CubicWord κ D T) := conj (∏ t, ∏ c, ∏ j, v t c j (w c (t,j)))
  have hg (π : G) (w : CubicWord κ D T) : g (moveCubicWord (blockPerm S π) w) = g w := by
    unfold g
    congr 1
    rw [prod_comm]
    conv_rhs => rw [prod_comm]
    refine prod_congr rfl fun c _ => ?_
    let F (p : T × Fin (κ.mult c)) := v p.1 c p.2 (w c p)
    have h := Equiv.prod_comp (blockPerm S π c) F
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type] at h
    refine Eq.trans ?_ h
    refine prod_congr rfl fun t _ => prod_congr rfl fun j _ => ?_
    by_cases ht : t ∈ S
    · have hπ := (π c (⟨t,ht⟩,j)).1.property
      simp [F, moveCubicWord, blockPerm, ht, ha _ ht, ha _ hπ]
    · simp [F, moveCubicWord, blockPerm, ht]
  have hfix : cubicProject S g = g := by
    funext w
    have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [cubicProject, hg, sum_const, card_univ, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hc _
  intro hz
  apply hne
  have he : raw f v = dot g f := by simp [dot, raw, g]
  rw [he, ← hfix, cubicProject_selfAdjoint, hz]
  simp [dot]


private theorem transfer {f : CubicForm κ D T} (hf : Local A f)
    {v : T → Input κ D} (hne : raw f v ≠ 0) {S : Finset T} (hSA : S ⊆ A)
    (a : Input κ D) (ha : ∀ t ∈ S, v t = a)
    {b : ℕ} (hb : 8 * b < S.card) :
    ∃ U : Finset T, U ⊆ A ∧ U.card = b + 1 ∧ cubicProject U f ≠ 0 := by
  obtain ⟨l,u,hu,hin,_⟩ := mix_block hf hne S hSA
  have hex : ∃ s : Finset (Site κ), b < (S.filter fun t => l t = s).card := by
    by_contra! h
    have hc := sum_le_sum (s := univ) (fun s _ => h s)
    have hsum := sum_fiberwise S l (fun _ => (1 : ℕ))
    simp only [sum_const, smul_eq_mul, mul_one] at hsum
    rw [hsum] at hc
    simp [Fintype.card_finset, κ.sum_mult] at hc
    omega
  obtain ⟨s,hs⟩ := hex
  obtain ⟨U,hU,hcard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hs)
  refine ⟨U,hU.trans ((filter_subset _ _).trans hSA),hcard,raw_project hu (fun c i =>
    ∑ k, if (⟨c,k⟩ : Site κ) ∈ s then a c k i else 0) ?_⟩
  intro t ht c j
  obtain ⟨htS, he⟩ := mem_filter.mp (hU ht)
  rw [hin t htS, ha t htS, he]
  rfl

abbrev dims (D : κ.Color → ℕ) (i : Site κ) := D i.1

def regroupWord : Word (dims (κ := κ) D) T ≃ CubicWord κ D T where
  toFun := fun w c p => w ⟨c,p.2⟩ p.1
  invFun := fun w i t => w i.1 (t,i.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem positive_energy {X : Type} {i : Fintype X} {f : X → ℂ} {z : ℝ}
    (h : z = @energy X i f) (hn : f ≠ 0) : 0 < z := h.symm ▸ @energy_pos X i f hn

private theorem sum_reindex {X Y : Type} {i : Fintype X} {j : Fintype Y}
    (e : X ≃ Y) (F : X → ℂ) (G : Y → ℂ) (h : ∀ x, F x = G (e x)) :
    ∑ x ∈ @Finset.univ X i, F x = ∑ y ∈ @Finset.univ Y j, G y :=
  by let := i; let := j; exact Fintype.sum_equiv e F G h

private theorem from_cluster {f : CubicForm κ D T} (hf : Local A f)
    {S : Finset T} (hSA : S ⊆ A) (hs : project S (f ∘ regroupWord) ≠ 0)
    {b : ℕ} (hb : 8 * b < S.card) :
    ∃ U : Finset T, U ⊆ A ∧ U.card = b + 1 ∧ cubicProject U f ≠ 0 := by
  let : DecidableEq (Site κ) := fun _ _ => Classical.propDecidable _
  let l (t : T) : Option T := if t ∈ S then none else some t
  let g := f ∘ regroupWord
  have hex : ∃ v : Option T → Factors (dims (κ := κ) D),
      ml g (fun t => rankOne (v (l t))) ≠ 0 := by
    by_contra! hz
    have hdot := pure_test l (project S g) (fun q hq => project_sym S g q (by
      intro i j hj
      have hh := hq i j
      by_cases h : q i j ∈ S <;> simp [l,hj,h] at hh
      exact hh)) hz
    have hpos := project_energy S g
    have hgt := positive_energy hpos hs

    have he := project_selfAdjoint S g g
    rw [he] at hdot
    unfold pair at hgt
    simp [hdot] at hgt
  obtain ⟨v,hv⟩ := hex
  let v' (s : Option T) : Input κ D := fun c j => v s ⟨c,j⟩
  refine transfer hf (v := v' ∘ l) ?_ (S := S) hSA (v' none) (fun t ht => by simp [l,ht]) hb
  have eq : ml g (fun t => rankOne (v (l t))) = raw f (v' ∘ l) := by
    unfold ml raw
    refine sum_reindex regroupWord _ _ fun w => ?_
    refine congrArg (g w * ·) (prod_congr rfl fun t _ => ?_)
    exact Fintype.prod_sigma (fun i : Site κ => v (l t) i (w i t))
  rwa [← eq]


private theorem B_le {H : ℕ} (hD : ∀ c, D c ≤ H) (a : ℕ) :
    B (dims (κ := κ) D) a ≤ a + 8 * (a + 1)^3 * (H + 1) := by
  let : DecidableEq (Site κ) := fun _ _ => Classical.propDecidable _
  let U := (univ : Finset (Finset (Site κ))).erase ∅
  have hc : U.card ≤ 8 := by
    refine card_erase_le.trans ?_
    simp [Fintype.card_finset, κ.sum_mult]
  unfold B cost
  apply Nat.add_le_add_left
  refine (sum_le_card_nsmul _ _ ((a + 1)^3 * (H + 1)) ?_).trans ?_
  · intro I _
    have hi : I.card ≤ 3 := card_le_univ I |>.trans_eq (site_card κ)
    apply Nat.mul_le_mul
    · exact (Nat.pow_le_pow_left (Nat.le_succ a) _).trans
        (Nat.pow_le_pow_right (by omega) hi)
    have small (J : Finset (Site κ)) (hJ : J.card ≤ 1) :
        ∏ i ∈ J, dims (κ := κ) D i ≤ H + 1 := by
      rcases Nat.eq_zero_or_pos J.card with hh | hh
      · rw [card_eq_zero.mp hh, prod_empty]; omega
      obtain ⟨i,rfl⟩ := card_eq_one.mp (show J.card = 1 by omega)
      rw [prod_singleton]
      exact (hD i.1).trans (Nat.le_succ _)
    by_cases h : I.card ≤ 1
    · exact (min_le_left _ _).trans (small I h)
    · exact (min_le_right _ _).trans (small Iᶜ (by rw [card_compl, site_card]; omega))
  · rw [smul_eq_mul, mul_assoc]
    exact Nat.mul_le_mul_right _ hc

private theorem block {b : ℕ} {f : CubicForm κ D T} (hf : Local A f) (hn : f ≠ 0)
    (hp : B (dims (κ := κ) D) (8*b) < A.card) :
    ∃ U : Finset T, U ⊆ A ∧ U.card = b + 1 ∧ cubicProject U f ≠ 0 := by
  let g := f ∘ regroupWord
  have hd : Diag A g := fun π h w => hf.1 π h (regroupWord w)
  have hg : g ≠ 0 := fun h => hn (funext fun w => congrFun h (regroupWord.symm w))
  obtain ⟨S,hS,hs,hs'⟩ := cluster hd hg (8*b) hp
  exact from_cluster hf hS hs' (by omega)

/-- Recompute the block after each projection, retaining all previously fixed slots. -/
private theorem pack (b : ℕ) {f : CubicForm κ D T} (hf : Local A f) (hn : f ≠ 0) :
    ∃ L, CubicCover A L ∧ cubicProjections L f ≠ 0 ∧
      (∀ U ∈ L, 1 ≤ U.card) ∧ (L.map Finset.card).sum = A.card ∧
      L.length ≤ A.card ∧ L.length ≤ A.card / (b+1) + B (dims (κ := κ) D) (8*b) := by
  induction A using Finset.strongInductionOn generalizing f
  rename_i A ih
  rcases A.eq_empty_or_nonempty with h | h
  · subst A
    exact ⟨[], .nil, hn, by simp, by simp, by simp, by simp⟩
  let N := B (dims (κ := κ) D) (8*b)
  let a := if N < A.card then b else 0
  have ha : B (dims (κ := κ) D) (8*a) < A.card := by
    unfold a
    split
    · assumption
    · simpa using card_pos.mpr h
  obtain ⟨U,hU,hu,hne⟩ := block hf hn ha
  have hpos : 0 < U.card := by omega
  have he := card_sdiff_of_subset hU
  have hle := card_le_card hU
  have hsub : A \ U ⊂ A := Finset.ssubset_iff_subset_ne.mpr
    ⟨sdiff_subset, fun e => by rw [e] at he; omega⟩
  obtain ⟨L,hL,hne',hpos',hs,hl,hb⟩ :=
    ih _ hsub (projected (S := U) hf) hne
  refine ⟨U :: L, .cons hU (card_pos.mp hpos) hL, hne', ?_, ?_, ?_, ?_⟩
  · intro V hV
    rcases List.mem_cons.mp hV with rfl | hv
    · exact hpos
    · exact hpos' V hv
  · simp only [List.map_cons, List.sum_cons, hs]; omega
  · rw [List.length_cons]; omega
  · rw [List.length_cons]
    change L.length + 1 ≤ A.card / (b + 1) + N
    by_cases hlt : N < A.card
    · have hsize : U.card = b+1 := by simpa [a,hlt] using hu
      have hdiv : A.card / (b+1) = (A \ U).card / (b+1) + 1 := by
        conv_lhs => rw [show A.card = (A \ U).card + (b+1) by omega]
        exact Nat.add_div_right _ (by omega)
      change L.length ≤ (A \ U).card / (b+1) + N at hb
      omega
    · exact (show L.length + 1 ≤ A.card by omega).trans
        ((Nat.le_of_not_gt hlt).trans (Nat.le_add_left _ _))

end SmallHeight

open SmallHeight
variable {κ : CubicFormat} {D : κ.Color → ℕ}

/-- Finite version of the small-height lemma. It holds without a choice of spectral type. -/
theorem cubic_cluster {p H b : ℕ} {f : CubicForm κ D (Fin p)}
    (hf : CubicInv f) (hn : f ≠ 0) (hD : ∀ c, D c ≤ H)
    (hp : 8 * b + 8 * (8 * b + 1)^3 * (H + 1) < p) :
    ∃ U : Finset (Fin p), U.card = b + 1 ∧ cubicProject U f ≠ 0 := by
  obtain ⟨U,_,hu,hp'⟩ := block (A := univ) (f := f) (b := b)
    ⟨fun π _ => hf.1 π,fun τ _ => hf.2 τ⟩ hn
    ((B_le hD _).trans_lt (by simpa using hp))
  exact ⟨U,hu,hp'⟩

/-- A full surviving partition for arbitrary cubic formats, including repeated colors. -/
theorem cubic_packing {p H : ℕ} (b : ℕ) {f : CubicForm κ D (Fin p)}
    (hf : CubicInv f) (hn : f ≠ 0) (hD : ∀ c, D c ≤ H) :
    ∃ L, CubicCover univ L ∧ cubicProjections L f ≠ 0 ∧
      (∀ U ∈ L, 1 ≤ U.card) ∧ (L.map Finset.card).sum = p ∧
      L.length ≤ p / (b+1) + (8 * b + 8 * (8*b+1)^3 * (H+1)) := by
  obtain ⟨L,hL,hne,hpos,hs,_,hl⟩ := pack (A := univ) (f := f) b
    ⟨fun π _ => hf.1 π,fun τ _ => hf.2 τ⟩ hn
  rw [card_univ, Fintype.card_fin] at hs hl
  exact ⟨L,hL,hne,hpos,hs,hl.trans (Nat.add_le_add_left (B_le hD _) _)⟩

end SecantCubic

