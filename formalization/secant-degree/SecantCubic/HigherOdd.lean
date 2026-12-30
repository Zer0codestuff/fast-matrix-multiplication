import SecantCubic.HigherSegre
import SecantCubic.HigherVeronese
import SecantCubic.KoszulMinor

/-!
# Section 10: Odd-Order Higher Segre and Veronese Constructions Below 2D

Unconditional formalization of the odd-order `k = 2*m + 1 >= 3` constructions from Section 10:
- Exact stars-and-bars cardinality `Fintype.card (MonotoneTuple d m) = (d + m - 1).choose m`
  for `d >= 1` (`card_monotoneTuple_eq_choose`).
- Odd-order Segre (`segre_odd_koszul_finite`, `segre_odd_below_two`):
  for every `m >= 1` and fixed `0 < c < 2`, `alpha_r = Theta_c(r)` uniformly for all
  `1 <= r <= c * d^m` and all sufficiently large `d`.
- Odd-order Veronese (`veronese_odd_koszul_finite`, `veronese_odd_below_two`):
  grouped symmetric Koszul specialization on `N = g.choose m * (2*M)^m` monomials with
  `N / D -> 1`, proving `alpha_r = Theta_c(r)` uniformly for all
  `1 <= r <= c * choose (d + m - 1) m` and all sufficiently large `d`.
-/

noncomputable section

namespace SecantCubic

open Finset Matrix MvPolynomial Filter Topology SecantThreshold.Koszul
open scoped Classical

section MonotoneTupleCardinality

private theorem orderEmb_ge_val {n m : ℕ} (e : Fin m ↪o Fin n) :
    ∀ i : Fin m, i.val ≤ (e i).val := by
  intro i
  induction h : i.val using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      have hk : k < m := by omega
      have hlt : (⟨k, hk⟩ : Fin m) < i := by
        rw [Fin.lt_def]; dsimp only; omega
      have hstep := e.strictMono hlt
      have hprev := ih k (by omega) ⟨k, hk⟩ rfl
      have hval : (e ⟨k, hk⟩).val < (e i).val := hstep
      omega

private theorem orderEmb_step_le {n m : ℕ} (e : Fin m ↪o Fin n) :
    ∀ (i j : Fin m), i.val ≤ j.val → (e i).val + (j.val - i.val) ≤ (e j).val := by
  intro i j hij
  induction hd : j.val - i.val generalizing j with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq; simp
  | succ t ih =>
    have hprev_lt : j.val - 1 < m := by omega
    let j' : Fin m := ⟨j.val - 1, hprev_lt⟩
    have hlt : j' < j := by rw [Fin.lt_def]; dsimp [j']; omega
    have hstep : (e j').val < (e j).val := e.strictMono hlt
    have hih := ih j' (by dsimp [j']; omega) (by dsimp [j']; omega)
    omega

/-- Exact stars-and-bars cardinality: for `d >= 1`,
`Fintype.card (MonotoneTuple d m) = (d + m - 1).choose m`. -/
theorem card_monotoneTuple_eq_choose (d m : ℕ) (hd : 1 ≤ d) :
    Fintype.card (MonotoneTuple d m) = (d + m - 1).choose m := by
  let N := d + m - 1
  have hcard_sub : Fintype.card { S : Finset (Fin N) // S.card = m } = N.choose m := by
    rw [Fintype.card_subtype]
    have heq : (univ.filter fun S : Finset (Fin N) => S.card = m) =
        Finset.powersetCard m (univ : Finset (Fin N)) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_sub]
  refine Fintype.card_congr
    { toFun := fun f =>
        ⟨univ.image (fun i : Fin m => ⟨(f.val i).val + i.val, by
          have := (f.val i).isLt; dsimp only [N]; omega⟩), by
          rw [Finset.card_image_of_injective, card_univ, Fintype.card_fin]
          intro i j hij
          have hv := congrArg Fin.val hij
          dsimp only at hv
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · have hmono : (f.val i).val ≤ (f.val j).val := f.property hlt.le
            have : i.val < j.val := hlt
            omega
          · rfl
          · have hmono : (f.val j).val ≤ (f.val i).val := f.property hgt.le
            have : j.val < i.val := hgt
            omega⟩
      invFun := fun S =>
        let e := S.val.orderEmbOfFin S.property
        ⟨fun i => ⟨(e i).val - i.val, by
          have hi : i.val < m := i.isLt
          have hlast := orderEmb_step_le e i ⟨m - 1, by omega⟩ (by change i.val ≤ m - 1; omega)
          have hlt := (e ⟨m - 1, by omega⟩).isLt
          dsimp only [N] at hlt
          have hge := orderEmb_ge_val e i
          dsimp only at hlast
          omega⟩, fun i j hij => by
          change (e i).val - i.val ≤ (e j).val - j.val
          have hij' : i.val ≤ j.val := hij
          have hstep := orderEmb_step_le e i j hij'
          have hgei := orderEmb_ge_val e i
          have hgej := orderEmb_ge_val e j
          omega⟩
      left_inv := fun f => by
        apply Subtype.ext
        let g : Fin m ↪o Fin N :=
          OrderEmbedding.ofStrictMono
            (fun i => ⟨(f.val i).val + i.val, by have := (f.val i).isLt; dsimp only [N]; omega⟩)
            (fun i j hij => by
              rw [Fin.lt_def]
              have hmono : (f.val i).val ≤ (f.val j).val := f.property hij.le
              have : i.val < j.val := hij
              dsimp only; omega)
        let S : Finset (Fin N) := univ.image g
        have hScard : S.card = m := by
          rw [Finset.card_image_of_injective _ g.injective, card_univ, Fintype.card_fin]
        have hord : S.orderEmbOfFin hScard = g := by
          have hrange : Set.range (S.orderEmbOfFin hScard) = Set.range g := by
            rw [Finset.range_orderEmbOfFin]
            ext x; simp [S]
          exact OrderEmbedding.eq_of_range_eq hrange
        funext i
        ext
        change ((S.orderEmbOfFin hScard) i).val - i.val = (f.val i).val
        rw [hord]
        change (f.val i).val + i.val - i.val = (f.val i).val
        omega
      right_inv := fun S => by
        apply Subtype.ext
        ext x
        simp only [mem_image, mem_univ, true_and]
        let e := S.val.orderEmbOfFin S.property
        constructor
        · rintro ⟨i, rfl⟩
          have hge := orderEmb_ge_val e i
          have heq : (⟨(e i).val - i.val + i.val, by
              have hi := (e i).isLt; dsimp only [N] at hi ⊢; omega⟩ : Fin N) = e i :=
            Fin.ext (by dsimp only; omega)
          rw [heq]
          exact Finset.orderEmbOfFin_mem S.val S.property i
        · intro hx
          have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
          obtain ⟨i, rfl⟩ := hmem
          refine ⟨i, Fin.ext ?_⟩
          have hge := orderEmb_ge_val e i
          change (e i).val - i.val + i.val = (e i).val
          omega }

end MonotoneTupleCardinality

section OddSegre

/-- Finite odd-order Segre Koszul construction (Section 10):
for `k = 2*m + 1` (`m >= 1`), `2*a + 1 <= d`, `2*M*b <= d^m`, and `r * R < 2 * M^2 * b`,
there exists a nonzero homogeneous equation of degree `r * R + 1` on `sigma_r`. -/
theorem segre_odd_koszul_finite {m d a b r : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a)
    (hd : 2 * a + 1 ≤ d) (hb : 2 * (2 * a + 1).choose a * b ≤ d ^ m)
    (hr : r * (2 * a).choose a < 2 * ((2 * a + 1).choose a) ^ 2 * b) :
    ∃ P : SegrePoly (2 * m + 1) d, P ≠ 0 ∧
      SegreEquation (2 * m + 1) d r (r * (2 * a).choose a + 1) P := by
  let res : Fin (2 * a + 1) → Fin d := Fin.castLE hd
  have hres_inj : Function.Injective res := Fin.castLE_injective hd
  have hcard_phys : Fintype.card (Physical a b) ≤ Fintype.card (Fin m → Fin d) := by
    have hsym : (2 * a + 1).choose (a + 1) = (2 * a + 1).choose a := by
      rw [show a + 1 = (2 * a + 1) - a by omega]
      exact Nat.choose_symm (by omega)
    simp only [Physical, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      koszulLabels_card, hsym, ← two_mul]
    exact hb
  let ePhys : Physical a b ≃ Fin (Fintype.card (Physical a b)) := Fintype.equivFin _
  let ePow : Fin (Fintype.card (Fin m → Fin d)) ≃ (Fin m → Fin d) := (Fintype.equivFin _).symm
  let phys : Physical a b → (Fin m → Fin d) := ePow ∘ Fin.castLE hcard_phys ∘ ePhys
  have hphys_inj : Function.Injective phys :=
    ePow.injective.comp ((Fin.castLE_injective hcard_phys).comp ePhys.injective)
  let s : SlicePositions a b (Fin (2 * m + 1) → Fin d) := fun i p q j =>
    if h0 : j.val = 0 then res i
    else if h1 : j.val ≤ m then phys p ⟨j.val - 1, by omega⟩
    else phys q ⟨j.val - (m + 1), by omega⟩
  have hs_inj : Function.Injective (fun t : Fin (2 * a + 1) × Physical a b × Physical a b =>
      s t.1 t.2.1 t.2.2) := by
    rintro ⟨i₁, p₁, q₁⟩ ⟨i₂, p₂, q₂⟩ heq
    have hi : i₁ = i₂ := by
      have h0 := congrFun heq ⟨0, by omega⟩
      simp only [s, dite_true] at h0
      exact hres_inj h0
    have hp : p₁ = p₂ := by
      apply hphys_inj
      funext t
      have h1 := congrFun heq ⟨t.val + 1, by omega⟩
      simp only [s, show t.val + 1 ≠ 0 by omega, dite_false,
        show t.val + 1 ≤ m by omega, dite_true] at h1
      simpa using h1
    have hq : q₁ = q₂ := by
      apply hphys_inj
      funext t
      have h2 := congrFun heq ⟨t.val + (m + 1), by omega⟩
      simp only [s, show t.val + (m + 1) ≠ 0 by omega, dite_false,
        show ¬ (t.val + (m + 1) ≤ m) by omega] at h2
      simpa using h2
    subst hi; subst hp; subst hq; rfl
  let T : SegreTensor (2 * m + 1) d :=
    Function.extend (fun t : Fin (2 * a + 1) × Physical a b × Physical a b => s t.1 t.2.1 t.2.2)
      (fun t => blockValue b t.1 t.2.1 t.2.2) 0
  have hT : ∀ i p q, T (s i p q) = blockValue b i p q := fun i p q =>
    hs_inj.extend_apply _ 0 (i, p, q)
  have hpure : ∀ v : SegreFactors (2 * m + 1) d,
      ∃ (x : Fin (2 * a + 1) → ℂ) (y z : Physical a b → ℂ),
        ∀ i p q, segrePure v (s i p q) = x i * y p * z q := by
    intro v
    refine ⟨fun i => v ⟨0, by omega⟩ (res i),
      fun p => ∏ t : Fin m, v ⟨t.val + 1, by omega⟩ (phys p t),
      fun q => ∏ t : Fin m, v ⟨t.val + (m + 1), by omega⟩ (phys q t), fun i p q => ?_⟩
    let e : Fin (2 * m + 1) ≃ Unit ⊕ Fin m ⊕ Fin m :=
      { toFun := fun j =>
          if h0 : j.val = 0 then Sum.inl ()
          else if h1 : j.val ≤ m then Sum.inr (Sum.inl ⟨j.val - 1, by omega⟩)
          else Sum.inr (Sum.inr ⟨j.val - (m + 1), by omega⟩)
        invFun := Sum.elim (fun _ => ⟨0, by omega⟩)
          (Sum.elim (fun t => ⟨t.val + 1, by have := t.isLt; omega⟩)
            (fun t => ⟨t.val + (m + 1), by have := t.isLt; omega⟩))
        left_inv := fun j => by
          have hj := j.isLt
          by_cases h0 : j.val = 0
          · simp only [h0, ↓reduceDIte, Sum.elim_inl]; exact Fin.ext h0.symm
          · by_cases h1 : j.val ≤ m
            · simp only [h0, h1, ↓reduceDIte, Sum.elim_inr, Sum.elim_inl]
              exact Fin.ext (by dsimp only; omega)
            · simp only [h0, h1, ↓reduceDIte, Sum.elim_inr]
              exact Fin.ext (by dsimp only; omega)
        right_inv := fun x => by
          rcases x with ⟨⟩ | (⟨t, ht⟩ | ⟨t, ht⟩)
          · simp
          · simp [show t + 1 ≠ 0 by omega, show t + 1 ≤ m by omega]
          · simp [show t + (m + 1) ≠ 0 by omega, show ¬ (t + (m + 1) ≤ m) by omega] }
    unfold segrePure
    rw [← Equiv.prod_comp e.symm (fun j => v j (s i p q j)), Fintype.prod_sum_type,
      Fintype.prod_sum_type, Fintype.prod_unique]
    have h0 : v (e.symm (Sum.inl ())) (s i p q (e.symm (Sum.inl ()))) = v ⟨0, by omega⟩ (res i) := by
      simp [e, s]
    have h1 : (∏ t : Fin m, v (e.symm (Sum.inr (Sum.inl t))) (s i p q (e.symm (Sum.inr (Sum.inl t))))) =
        ∏ t : Fin m, v ⟨t.val + 1, by omega⟩ (phys p t) :=
      prod_congr rfl fun t _ => by
        simp [e, s, show t.val + 1 ≠ 0 by omega, show t.val + 1 ≤ m by omega]
    have h2 : (∏ t : Fin m, v (e.symm (Sum.inr (Sum.inr t))) (s i p q (e.symm (Sum.inr (Sum.inr t))))) =
        ∏ t : Fin m, v ⟨t.val + (m + 1), by omega⟩ (phys q t) :=
      prod_congr rfl fun t _ => by
        simp [e, s, show t.val + (m + 1) ≠ 0 by omega, show ¬ (t.val + (m + 1) ≤ m) by omega]
    rw [h0, h1, h2, mul_assoc]
  obtain ⟨P, hPne, hPhom, hPvan⟩ := koszul_equation s ha hr T hT segrePure hpure
  exact ⟨P, hPne, hPhom, hPvan⟩

/-- Section 10 odd-order Segre theorem: for every `m >= 1` and fixed `0 < c < 2`,
`alpha_r = Theta_c(r)` uniformly for all `1 <= r <= c * d^m` and all sufficiently large `d`. -/
theorem segre_odd_below_two {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    ∃ C : ℕ, ∀ᶠ d : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ c * ((d ^ m : ℕ) : ℝ) →
      ((r : ℕ) : WithTop ℕ) < segreAlpha (2 * m + 1) d r ∧
      segreAlpha (2 * m + 1) d r ≤ ((C * r : ℕ) : WithTop ℕ) := by
  obtain ⟨a, ha, hratio⟩ := SecantThreshold.choose_ratio c hc2
  let M := (2 * a + 1).choose a
  let R := (2 * a).choose a
  have hM : 0 < M := Nat.choose_pos (by omega)
  have hpow_top : Tendsto (fun d : ℕ => d ^ m) atTop atTop :=
    tendsto_atTop_mono (fun d => Nat.le_self_pow (by omega : m ≠ 0) d) tendsto_id
  refine ⟨R + 1, ?_⟩
  filter_upwards [hpow_top.eventually (koszul_packing hM hc0 hratio 0),
    eventually_ge_atTop (2 * a + 1)] with d hd hd_ge
  obtain ⟨b, hb0, hr0⟩ := hd
  intro r hr1 hrc
  have hr_fl : r ≤ ⌊c * ((d ^ m : ℕ) : ℝ)⌋₊ := Nat.le_floor hrc
  have hr_lt : r * R < 2 * M ^ 2 * b := lt_of_le_of_lt (Nat.mul_le_mul_right R hr_fl) hr0
  have hb_fit : 2 * (2 * a + 1).choose a * b ≤ d ^ m := by simpa [M] using hb0
  obtain ⟨P, hPne, hPEq⟩ := segre_odd_koszul_finite hm ha hd_ge hb_fit hr_lt
  constructor
  · apply lt_of_le_of_ne
    · apply le_sInf
      rintro q ⟨n, rfl, Q, hQne, hQEq⟩
      by_contra hlt
      push Not at hlt
      exact hQne (segre_elementary (2 * m + 1) d r n (WithTop.coe_lt_coe.mp hlt).le Q hQEq)
    · intro heq
      have hno := segre_elementary (2 * m + 1) d r r le_rfl
      have hmem : ((r : ℕ) : WithTop ℕ) < segreAlpha (2 * m + 1) d r := by
        by_contra hle
        push Not at hle
        have hlt : segreAlpha (2 * m + 1) d r < ((r + 1 : ℕ) : WithTop ℕ) :=
          lt_of_le_of_lt hle (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self r))
        obtain ⟨q, ⟨n, rfl, Q, hQne, hQEq⟩, hqn⟩ := sInf_lt_iff.mp hlt
        exact hQne (segre_elementary (2 * m + 1) d r n
          (Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp hqn)) Q hQEq)
      exact hmem.ne heq
  · have hle : segreAlpha (2 * m + 1) d r ≤ ((r * R + 1 : ℕ) : WithTop ℕ) :=
      sInf_le ⟨r * R + 1, rfl, P, hPne, hPEq⟩
    refine hle.trans (WithTop.coe_le_coe.mpr ?_)
    nlinarith

end OddSegre

section OddVeronese

set_option maxHeartbeats 800000 in
/-- Finite odd-order Veronese grouped Koszul construction (Section 10):
reserving `2*a + 1` coordinates and `g` disjoint groups of size `2*M = 2 * choose (2a+1) a`,
taking `b = g.choose m * (2*M)^(m-1)` blocks produces a nonzero homogeneous degree-`(r*R + 1)`
equation whenever `r * R < 2 * M^2 * b`. -/
theorem veronese_odd_koszul_finite {m d a g r : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a)
    (hd : 2 * a + 1 + 2 * (2 * a + 1).choose a * g ≤ d)
    (hr : r * (2 * a).choose a <
      2 * ((2 * a + 1).choose a) ^ 2 * (g.choose m * (2 * (2 * a + 1).choose a) ^ (m - 1))) :
    ∃ P : VeronesePoly (2 * m + 1) d, P ≠ 0 ∧
      VeroneseEquation (2 * m + 1) d r (r * (2 * a).choose a + 1) P := by
  let M := (2 * a + 1).choose a
  have hfit : Fintype.card (Fin (2 * a + 1)) + Fintype.card (Fin g × KoszulLabels a) ≤ d := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, koszulLabels_card]
    linarith
  obtain ⟨res, grp, hres_inj, hgrp_inj, hdisj⟩ := coordinate_partition hfit
  let BIdx := { S : Finset (Fin g) // S.card = m } × (Fin (m - 1) → KoszulLabels a)
  let b : ℕ := g.choose m * (2 * M) ^ (m - 1)
  have hcard_B : Fintype.card BIdx = b := by
    have hS : Fintype.card { S : Finset (Fin g) // S.card = m } = g.choose m := by
      rw [Fintype.card_subtype]
      have heq : (univ.filter fun S : Finset (Fin g) => S.card = m) =
          Finset.powersetCard m (univ : Finset (Fin g)) := by
        ext S; simp [Finset.mem_powersetCard]
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    simp only [BIdx, Fintype.card_prod, hS, Fintype.card_fun, koszulLabels_card, Fintype.card_fin, b, M]
  let eB : Fin b ≃ BIdx := (Fintype.equivFinOfCardEq hcard_B).symm
  -- Map each physical label `p = (u₀, idx)` to its `m` group-labeled coordinates.
  let monPair (p : Physical a b) (t : Fin m) : Fin g × KoszulLabels a :=
    let B := eB p.2
    let γ := B.1.val.orderEmbOfFin B.1.property t
    if ht : t.val = 0 then (γ, p.1) else (γ, B.2 ⟨t.val - 1, by have := t.isLt; omega⟩)
  let mon (p : Physical a b) (t : Fin m) : Fin d := grp (monPair p t)
  let eSplit : Fin (2 * m + 1) ≃ Unit ⊕ Fin m ⊕ Fin m :=
    { toFun := fun j =>
        if h0 : j.val = 0 then Sum.inl ()
        else if h1 : j.val ≤ m then Sum.inr (Sum.inl ⟨j.val - 1, by omega⟩)
        else Sum.inr (Sum.inr ⟨j.val - (m + 1), by have := j.isLt; omega⟩)
      invFun := Sum.elim (fun _ => ⟨0, by omega⟩)
        (Sum.elim (fun t => ⟨t.val + 1, by have := t.isLt; omega⟩)
          (fun t => ⟨t.val + (m + 1), by have := t.isLt; omega⟩))
      left_inv := fun j => by
        have hj := j.isLt
        by_cases h0 : j.val = 0
        · simp only [h0, ↓reduceDIte, Sum.elim_inl]; exact Fin.ext h0.symm
        · by_cases h1 : j.val ≤ m
          · simp only [h0, h1, ↓reduceDIte, Sum.elim_inr, Sum.elim_inl]
            exact Fin.ext (by dsimp only; omega)
          · simp only [h0, h1, ↓reduceDIte, Sum.elim_inr]
            exact Fin.ext (by dsimp only; omega)
      right_inv := fun x => by
        rcases x with ⟨⟩ | (⟨t, ht⟩ | ⟨t, ht⟩)
        · simp
        · simp [show t + 1 ≤ m by omega]
        · simp [show ¬ (t + (m + 1) ≤ m) by omega] }
  let raw (i : Fin (2 * a + 1)) (p q : Physical a b) : Fin (2 * m + 1) → Fin d :=
    Sum.elim (fun _ => res i) (Sum.elim (mon p) (mon q)) ∘ eSplit
  let s : SlicePositions a b (MonotoneTuple d (2 * m + 1)) := fun i p q => sortTuple (raw i p q)
  -- Helper: multiplicity of any coordinate `x : Fin d` in `s i p q` equals its count in `raw i p q`.
  have hcount_eq : ∀ {i₁ i₂ : Fin (2 * a + 1)} {p₁ q₁ p₂ q₂ : Physical a b},
      s i₁ p₁ q₁ = s i₂ p₂ q₂ →
      ∀ x : Fin d,
        (univ.filter fun j : Fin (2 * m + 1) => raw i₁ p₁ q₁ j = x).card =
        (univ.filter fun j : Fin (2 * m + 1) => raw i₂ p₂ q₂ j = x).card := by
    intro i₁ i₂ p₁ q₁ p₂ q₂ heq x
    have hval := congrArg Subtype.val heq
    have hcnt : ∀ (f : Fin (2 * m + 1) → Fin d),
        (univ.filter fun j => f j = x).card =
        (univ.filter fun j => (sortTuple f).val j = x).card := fun f => by
      refine Finset.card_bij (fun j _ => (Tuple.sort f).symm j) ?_ ?_ ?_
      · intro j hj
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simpa [sortTuple] using (mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; exact (Tuple.sort f).symm.injective h
      · intro j hj
        refine ⟨Tuple.sort f j, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩, by simp⟩
    rw [hcnt (raw i₁ p₁ q₁), hcnt (raw i₂ p₂ q₂), hval]
  -- Count occurrences of a coordinate `res i'` in `raw i p q`.
  have hcnt_raw_res : ∀ (i i' : Fin (2 * a + 1)) (p q : Physical a b),
      (univ.filter fun j => raw i p q j = res i').card = if i = i' then 1 else 0 := by
    intro i i' p q
    have hbij : (univ.filter fun j => raw i p q j = res i').card =
        (univ.filter fun y : Unit ⊕ Fin m ⊕ Fin m =>
          Sum.elim (fun _ => res i) (Sum.elim (mon p) (mon q)) y = res i').card := by
      refine Finset.card_bij (fun j _ => eSplit j)
        (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => eSplit.injective h)
        (fun y hy => ⟨eSplit.symm y, mem_filter.mpr ⟨mem_univ _, by simpa [raw] using (mem_filter.mp hy).2⟩, by simp⟩)
    rw [hbij, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : ∀ t : Fin m, mon p t ≠ res i' := fun t => (hdisj i' (monPair p t)).symm
    have h2 : ∀ t : Fin m, mon q t ≠ res i' := fun t => (hdisj i' (monPair q t)).symm
    simp only [h1, h2, ite_false, sum_const_zero, add_zero]
    by_cases hii' : i = i'
    · subst hii'; simp
    · have hne : res i ≠ res i' := fun h => hii' (hres_inj h)
      simp [hii', hne]
  have hcnt_raw_grp : ∀ (i : Fin (2 * a + 1)) (p q : Physical a b) (x : Fin g × KoszulLabels a),
      (univ.filter fun j => raw i p q j = grp x).card =
      (univ.filter fun t : Fin m => monPair p t = x).card +
      (univ.filter fun t : Fin m => monPair q t = x).card := by
    intro i p q x
    have hbij : (univ.filter fun j => raw i p q j = grp x).card =
        (univ.filter fun y : Unit ⊕ Fin m ⊕ Fin m =>
          Sum.elim (fun _ => res i) (Sum.elim (mon p) (mon q)) y = grp x).card := by
      refine Finset.card_bij (fun j _ => eSplit j)
        (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => eSplit.injective h)
        (fun y hy => ⟨eSplit.symm y, mem_filter.mpr ⟨mem_univ _, by simpa [raw] using (mem_filter.mp hy).2⟩, by simp⟩)
    rw [hbij, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [Sum.elim_inl, Sum.elim_inr, hdisj i x, ite_false, zero_add]
    rw [Finset.card_filter, Finset.card_filter]
    congr 1 <;> refine sum_congr rfl fun t _ => by simp [mon, hgrp_inj.eq_iff]
  have hcnt_group_mon : ∀ (p : Physical a b) (γ : Fin g),
      (∑ u : KoszulLabels a, (univ.filter fun t : Fin m => monPair p t = (γ, u)).card) =
      if γ ∈ (eB p.2).1.val then 1 else 0 := by
    intro p γ
    let e := (eB p.2).1.val.orderEmbOfFin (eB p.2).1.property
    have hsum : (∑ u : KoszulLabels a, (univ.filter fun t : Fin m => monPair p t = (γ, u)).card) =
        (univ.filter fun t : Fin m => e t = γ).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun t _ => ?_
      have hfst : (monPair p t).1 = e t := by
        dsimp only [monPair, e]
        split_ifs <;> rfl
      by_cases ht : e t = γ
      · rw [ite_eq_left ht]
        rw [Finset.sum_eq_single (monPair p t).2]
        · have heq : monPair p t = (γ, (monPair p t).2) := Prod.ext (hfst.trans ht) rfl
          rw [ite_eq_left heq]
        · intro u _ hu
          have hne : monPair p t ≠ (γ, u) := fun h => hu (congrArg Prod.snd h).symm
          simp [hne]
        · intro hm; exact (hm (mem_univ _)).elim
      · rw [ite_eq_right ht]
        refine sum_eq_zero fun u _ => ?_
        have hne : monPair p t ≠ (γ, u) := fun h => ht (hfst.symm.trans (congrArg Prod.fst h))
        simp [hne]
    rw [hsum]
    by_cases hγ : γ ∈ (eB p.2).1.val
    · rw [ite_eq_left hγ]
      have hmem : γ ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hγ
      obtain ⟨t₀, rfl⟩ := hmem
      have hfilt : (univ.filter fun t : Fin m => e t = e t₀) = {t₀} := by
        ext t; simp [e.injective.eq_iff]
      rw [hfilt, card_singleton]
    · rw [ite_eq_right hγ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ heq
      exact hγ (heq ▸ Finset.orderEmbOfFin_mem _ _ t)
  -- Key factorization: `s i₁ p₁ q₁ = s i₂ p₂ q₂ -> blockValue b i₁ p₁ q₁ = blockValue b i₂ p₂ q₂`!
  have hfac_one : ∀ {i₁ i₂ : Fin (2 * a + 1)} {p₁ q₁ p₂ q₂ : Physical a b},
      s i₁ p₁ q₁ = s i₂ p₂ q₂ → p₁.2 = q₁.2 →
      i₁ = i₂ ∧ p₂.2 = q₂.2 ∧ p₂.2 = p₁.2 ∧
        ((p₁.1 = p₂.1 ∧ q₁.1 = q₂.1) ∨ (p₁.1 = q₂.1 ∧ q₁.1 = p₂.1)) := by
    intro i₁ i₂ p₁ q₁ p₂ q₂ heq hdiag1
    have hi : i₁ = i₂ := by
      have hc := hcount_eq heq (res i₁)
      rw [hcnt_raw_res, hcnt_raw_res, ite_eq_left rfl] at hc
      by_contra hne
      rw [ite_eq_right (Ne.symm hne)] at hc
      omega
    have hgrp_cnt : ∀ γ : Fin g,
        (if γ ∈ (eB p₁.2).1.val then 1 else 0) + (if γ ∈ (eB q₁.2).1.val then 1 else 0) =
        (if γ ∈ (eB p₂.2).1.val then 1 else 0) + (if γ ∈ (eB q₂.2).1.val then 1 else 0) := by
      intro γ
      have hsum := Finset.sum_congr rfl fun (u : KoszulLabels a) (_ : u ∈ univ) =>
        hcount_eq heq (grp (γ, u))
      simp_rw [hcnt_raw_grp, Finset.sum_add_distrib, hcnt_group_mon] at hsum
      exact hsum
    have hS_eq : (eB p₂.2).1 = (eB p₁.2).1 ∧ (eB q₂.2).1 = (eB p₁.2).1 := by
      have hmem : ∀ γ : Fin g,
          (γ ∈ (eB p₂.2).1.val ↔ γ ∈ (eB p₁.2).1.val) ∧
          (γ ∈ (eB q₂.2).1.val ↔ γ ∈ (eB p₁.2).1.val) := by
        intro γ
        have hc := hgrp_cnt γ
        rw [← hdiag1] at hc
        by_cases h1 : γ ∈ (eB p₁.2).1.val <;>
          by_cases h2 : γ ∈ (eB p₂.2).1.val <;>
          by_cases h3 : γ ∈ (eB q₂.2).1.val
        all_goals
          simp only [h1, h2, h3, ite_true, ite_false] at hc
          first | exact ⟨by tauto, by tauto⟩ | omega
      exact ⟨Subtype.ext (Finset.ext fun γ => (hmem γ).1),
             Subtype.ext (Finset.ext fun γ => (hmem γ).2)⟩
    -- Check `monPair p₂ t` and `monPair q₂ t` for every `t : Fin m`!
    have hpair_cnt : ∀ (γ : Fin g) (u : KoszulLabels a),
        (univ.filter fun t : Fin m => monPair p₁ t = (γ, u)).card +
        (univ.filter fun t : Fin m => monPair q₁ t = (γ, u)).card =
        (univ.filter fun t : Fin m => monPair p₂ t = (γ, u)).card +
        (univ.filter fun t : Fin m => monPair q₂ t = (γ, u)).card := fun γ u => by
      have hc := hcount_eq heq (grp (γ, u))
      rwa [hcnt_raw_grp, hcnt_raw_grp] at hc
    -- Helper: for `p` with `(eB p.2).1 = S₀`, `filter (monPair p · = (e₀ t, u))` is `{t}` iff `(monPair p t).2 = u`.
    let S₀ := (eB p₁.2).1
    let e₀ := S₀.val.orderEmbOfFin S₀.property
    have hmon_at : ∀ (p : Physical a b) (hp : (eB p.2).1 = S₀) (t : Fin m) (u : KoszulLabels a),
        (univ.filter fun s : Fin m => monPair p s = (e₀ t, u)).card =
        if (monPair p t).2 = u then 1 else 0 := by
      intro p hp t u
      have hfst : ∀ s : Fin m, (monPair p s).1 = e₀ s := fun s => by
        dsimp only [monPair]
        have heq_emb : (eB p.2).1.val.orderEmbOfFin (eB p.2).1.property s = e₀ s := by
          have hgen : ∀ (A B : { S : Finset (Fin g) // S.card = m }),
              A = B → A.val.orderEmbOfFin A.property s = B.val.orderEmbOfFin B.property s := by
            rintro A _ rfl; rfl
          exact hgen (eB p.2).1 S₀ hp
        split_ifs <;> exact heq_emb
      by_cases hu : (monPair p t).2 = u
      · rw [ite_eq_left hu]
        have hfilt : (univ.filter fun s : Fin m => monPair p s = (e₀ t, u)) = {t} := by
          ext s
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro h
            exact e₀.injective ((hfst s).symm.trans (congrArg Prod.fst h))
          · rintro rfl
            exact Prod.ext (hfst s) hu
        rw [hfilt, card_singleton]
      · rw [ite_eq_right hu, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s _ h
        have hst : s = t := e₀.injective ((hfst s).symm.trans (congrArg Prod.fst h))
        subst hst
        exact hu (congrArg Prod.snd h)
    have hS1q : (eB q₁.2).1 = S₀ := by rw [← hdiag1]
    have hrest_eq : (eB p₂.2).2 = (eB p₁.2).2 ∧ (eB q₂.2).2 = (eB p₁.2).2 := by
      have hpt : ∀ k : Fin (m - 1),
          (eB p₂.2).2 k = (eB p₁.2).2 k ∧ (eB q₂.2).2 k = (eB p₁.2).2 k := by
        intro k
        let t : Fin m := ⟨k.val + 1, by have := k.isLt; omega⟩
        have ht0 : t.val ≠ 0 := by dsimp [t]; omega
        have hk_idx : (⟨t.val - 1, by have := t.isLt; omega⟩ : Fin (m - 1)) = k :=
          Fin.ext (Nat.add_sub_cancel k.val 1)
        have h1 := hpair_cnt (e₀ t) ((eB p₁.2).2 k)
        rw [hmon_at p₁ rfl t, hmon_at q₁ hS1q t, hmon_at p₂ hS_eq.1 t, hmon_at q₂ hS_eq.2 t] at h1
        have hp_at : ∀ p : Physical a b, (monPair p t).2 = (eB p.2).2 k := fun p => by
          dsimp only [monPair]
          rw [dite_eq_right ht0, hk_idx]
        rw [hp_at p₁, hp_at q₁, hp_at p₂, hp_at q₂, ← hdiag1] at h1
        by_cases ha' : (eB p₂.2).2 k = (eB p₁.2).2 k <;>
          by_cases hb' : (eB q₂.2).2 k = (eB p₁.2).2 k
        all_goals
          simp only [ha', hb', ite_true, ite_false] at h1
          first | exact ⟨ha', hb'⟩ | omega
      exact ⟨funext fun k => (hpt k).1, funext fun k => (hpt k).2⟩
    have hp2_eq : p₂.2 = p₁.2 := eB.injective (Prod.ext hS_eq.1 hrest_eq.1)
    have hq2_eq : q₂.2 = p₁.2 := eB.injective (Prod.ext hS_eq.2 hrest_eq.2)
    -- Finally, compare the unordered pair in group `e₀ ⟨0, hm⟩`!
    let t0 : Fin m := ⟨0, hm⟩
    have hpair0 : ∀ u : KoszulLabels a,
        (if p₁.1 = u then 1 else 0) + (if q₁.1 = u then 1 else 0) =
        (if p₂.1 = u then 1 else 0) + (if q₂.1 = u then 1 else 0) := by
      intro u
      have h1 := hpair_cnt (e₀ t0) u
      rw [hmon_at p₁ rfl t0, hmon_at q₁ hS1q t0, hmon_at p₂ hS_eq.1 t0, hmon_at q₂ hS_eq.2 t0] at h1
      have hp0 : ∀ p : Physical a b, (monPair p t0).2 = p.1 := fun p => by
        dsimp only [monPair, t0]; rfl
      rw [hp0 p₁, hp0 q₁, hp0 p₂, hp0 q₂] at h1
      exact h1
    have h0_p1 := hpair0 p₁.1
    have h0_q1 := hpair0 q₁.1
    have h0_p2 := hpair0 p₂.1
    have h0_q2 := hpair0 q₂.1
    refine ⟨hi, hq2_eq.trans hp2_eq.symm |>.symm, hp2_eq, ?_⟩
    by_cases hp1p2 : p₁.1 = p₂.1
    · left
      refine ⟨hp1p2, ?_⟩
      by_contra hne
      rw [hp1p2] at h0_q1
      by_cases h1 : p₂.1 = q₁.1 <;> by_cases h2 : q₂.1 = q₁.1
      · exact hne (h1.symm.trans (by
          rw [← h1] at h0_q1
          by_cases h3 : p₂.1 = q₂.1
          · exact h3
          · simp [h3, Ne.symm h3] at h0_q1))
      · simp only [h1, h2, ite_true, ite_false] at h0_q1; omega
      · exact hne h2.symm
      · simp only [h1, h2, ite_true, ite_false] at h0_q1; omega
    · right
      have h1 : p₁.1 = q₂.1 := by
        by_contra hne
        have hne' : p₂.1 ≠ p₁.1 := Ne.symm hp1p2
        have hne2 : q₂.1 ≠ p₁.1 := Ne.symm hne
        simp only [ite_true, hne', hne2, ite_false] at h0_p1
        split_ifs at h0_p1 <;> omega
      have h2 : q₁.1 = p₂.1 := by
        by_contra hne
        have hne1 : p₁.1 ≠ p₂.1 := hp1p2
        have hne2 : q₁.1 ≠ p₂.1 := hne
        rw [← h1] at h0_p2
        simp only [hne1, hne2, ite_true, ite_false] at h0_p2
        omega
      exact ⟨h1, h2⟩
  have hfac : (fun t : Fin (2 * a + 1) × Physical a b × Physical a b => blockValue b t.1 t.2.1 t.2.2).FactorsThrough
      (fun t : Fin (2 * a + 1) × Physical a b × Physical a b => s t.1 t.2.1 t.2.2) := by
    rintro ⟨i₁, p₁, q₁⟩ ⟨i₂, p₂, q₂⟩ heq
    dsimp only
    by_cases h1 : p₁.2 = q₁.2
    · obtain ⟨rfl, h2, _, hor⟩ := hfac_one heq h1
      unfold blockValue
      rw [ite_eq_left h1, ite_eq_left h2]
      rcases hor with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · rw [hA, hB]
      · rw [hA, hB]
        exact congrArg (fun X => X p₂.1 q₂.1) (symKoszulSlice_symmetric a i₁)
    · have h2 : p₂.2 ≠ q₂.2 := by
        intro h2eq
        obtain ⟨_, h1eq, _, _⟩ := hfac_one heq.symm h2eq
        exact h1 h1eq
      unfold blockValue
      rw [ite_eq_right h1, ite_eq_right h2]
  let T : VeroneseTensor (2 * m + 1) d :=
    Function.extend (fun t : Fin (2 * a + 1) × Physical a b × Physical a b => s t.1 t.2.1 t.2.2)
      (fun t => blockValue b t.1 t.2.1 t.2.2) 0
  have hT : ∀ i p q, T (s i p q) = blockValue b i p q := fun i p q =>
    hfac.extend_apply 0 (i, p, q)
  have hpure : ∀ v : Fin d → ℂ,
      ∃ (x : Fin (2 * a + 1) → ℂ) (y z : Physical a b → ℂ),
        ∀ i p q, veronesePure v (s i p q) = x i * y p * z q := by
    intro v
    refine ⟨fun i => v (res i), fun p => ∏ t : Fin m, v (mon p t),
      fun q => ∏ t : Fin m, v (mon q t), fun i p q => ?_⟩
    unfold veronesePure s sortTuple
    refine (Equiv.prod_comp (Tuple.sort (raw i p q)) (fun j => v (raw i p q j))).trans ?_
    rw [← Equiv.prod_comp eSplit.symm (fun j => v (raw i p q j)), Fintype.prod_sum_type,
      Fintype.prod_sum_type, Fintype.prod_unique]
    simp [raw, mul_assoc]
  obtain ⟨P, hPne, hPhom, hPvan⟩ := koszul_equation s ha hr T hT veronesePure hpure
  exact ⟨P, hPne, hPhom, hPvan⟩

/-- Asymptotic ratio `(2*M)^m * g.choose m / (d + m - 1).choose m -> 1` for
`g = (d - n) / (2 * M)` (Section 10). -/
private theorem veronese_group_density (m n M : ℕ) (hm : 1 ≤ m) (hM : 0 < M) :
    Tendsto (fun d : ℕ =>
      ((((d - n) / (2 * M)).choose m * (2 * M) ^ m : ℕ) : ℝ) /
        (((d + m - 1).choose m : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hM2 : 0 < 2 * M := by omega
  have hfac_eq : ∀ d : ℕ, d ≥ n + 2 * M * m →
      ((((d - n) / (2 * M)).choose m * (2 * M) ^ m : ℕ) : ℝ) /
        (((d + m - 1).choose m : ℕ) : ℝ) =
      ∏ j ∈ Finset.range m,
        (((2 * M * ((d - n) / (2 * M) - j) : ℕ) : ℝ) / ((d + m - 1 - j : ℕ) : ℝ)) := by
    intro d hd
    let g := (d - n) / (2 * M)
    have hgm : m ≤ g := by
      dsimp only [g]
      have : 2 * M * m ≤ d - n := by omega
      exact (Nat.le_div_iff_mul_le hM2).mpr (by linarith)
    have hdesc_g : (g.choose m * m.factorial : ℕ) = ∏ j ∈ Finset.range m, (g - j) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hdesc_d : ((d + m - 1).choose m * m.factorial : ℕ) =
        ∏ j ∈ Finset.range m, (d + m - 1 - j) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hmf_ne : ((m.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hd1 : 1 ≤ d := by
      have : 1 ≤ 2 * M * m := Nat.mul_pos hM2 (by omega)
      omega
    have hden_ne : (((d + m - 1).choose m : ℕ) : ℝ) ≠ 0 := by
      apply Nat.cast_ne_zero.mpr
      exact (Nat.choose_pos (by omega)).ne'
    have hnum_eq : ((g.choose m * (2 * M) ^ m : ℕ) : ℝ) * (m.factorial : ℝ) =
        ∏ j ∈ Finset.range m, ((2 * M * (g - j) : ℕ) : ℝ) := by
      have hnat : g.choose m * (2 * M) ^ m * m.factorial =
          ∏ j ∈ Finset.range m, (2 * M * (g - j)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← hdesc_g]
        ring
      exact_mod_cast hnat
    have hden_eq : (((d + m - 1).choose m : ℕ) : ℝ) * (m.factorial : ℝ) =
        ∏ j ∈ Finset.range m, ((d + m - 1 - j : ℕ) : ℝ) := by
      exact_mod_cast hdesc_d
    rw [Finset.prod_div_distrib, ← hnum_eq, ← hden_eq,
      mul_div_mul_right _ _ hmf_ne]
  have hterm_lim : ∀ j ∈ Finset.range m,
      Tendsto (fun d : ℕ =>
        ((2 * M * ((d - n) / (2 * M) - j) : ℕ) : ℝ) / ((d + m - 1 - j : ℕ) : ℝ))
        atTop (𝓝 1) := by
    intro j hj
    have hjm : j < m := mem_range.mp hj
    -- Squeeze between `(d - C) / (d + m)` and `(d + m) / (d + m) = 1`.
    let C : ℕ := n + 2 * M * (j + 1)
    have hlo : Tendsto (fun d : ℕ => ((d : ℝ) - (C : ℝ)) / ((d : ℝ) + (m : ℝ))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun d : ℕ => (1 : ℝ) - ((C : ℝ) + (m : ℝ)) / ((d : ℝ) + (m : ℝ)))
          atTop (𝓝 (1 - 0)) := by
        refine tendsto_const_nhds.sub ?_
        exact tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with d hd1
      have hpos : (d : ℝ) + (m : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (C + 1)] with d hd
      have hdiv : d - n < 2 * M * ((d - n) / (2 * M)) + 2 * M := by
        have hdm := Nat.div_add_mod (d - n) (2 * M)
        have hmod := Nat.mod_lt (d - n) hM2
        omega
      have hC_ge_n : n + 2 * M * j + 2 * M = C := by dsimp [C]; ring
      have hnum_ge : d - C ≤ 2 * M * ((d - n) / (2 * M) - j) := by
        have h1 : j ≤ (d - n) / (2 * M) := by
          have : 2 * M * j ≤ d - n := by omega
          exact (Nat.le_div_iff_mul_le hM2).mpr (by linarith)
        rw [Nat.mul_sub_left_distrib]
        omega
      have hden_le : d + m - 1 - j ≤ d + m := by omega
      have hpos1 : (0 : ℝ) < (d + m - 1 - j : ℕ) := by
        exact_mod_cast (show 0 < d + m - 1 - j by omega)
      have hpos2 : (0 : ℝ) < (d : ℝ) + (m : ℝ) := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hnum_real : (d : ℝ) - (C : ℝ) ≤ ((2 * M * ((d - n) / (2 * M) - j) : ℕ) : ℝ) := by
        have hle : ((d - C : ℕ) : ℝ) ≤ ((2 * M * ((d - n) / (2 * M) - j) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnum_ge
        rw [Nat.cast_sub (by omega)] at hle
        exact hle
      have hden_real : ((d + m - 1 - j : ℕ) : ℝ) ≤ (d : ℝ) + (m : ℝ) := by exact_mod_cast hden_le
      calc
        ((d : ℝ) - (C : ℝ)) / ((d : ℝ) + (m : ℝ))
          ≤ ((2 * M * ((d - n) / (2 * M) - j) : ℕ) : ℝ) / ((d : ℝ) + (m : ℝ)) :=
            div_le_div_of_nonneg_right hnum_real hpos2.le
        _ ≤ ((2 * M * ((d - n) / (2 * M) - j) : ℕ) : ℝ) / ((d + m - 1 - j : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos1 hden_real
    · filter_upwards [eventually_ge_atTop (n + 1)] with d hd
      have hnum_le : 2 * M * ((d - n) / (2 * M) - j) ≤ d + m - 1 - j := by
        have h1 : 2 * M * ((d - n) / (2 * M)) ≤ d - n := Nat.mul_div_le (d - n) (2 * M)
        have h2 : 2 * M * ((d - n) / (2 * M) - j) ≤ 2 * M * ((d - n) / (2 * M)) :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        omega
      have hpos : (0 : ℝ) < ((d + m - 1 - j : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < d + m - 1 - j by omega)
      rw [div_le_one hpos]
      exact_mod_cast hnum_le
  have hprod_lim : Tendsto (fun d : ℕ =>
      ∏ j ∈ Finset.range m,
        (((2 * M * ((d - n) / (2 * M) - j) : ℕ) : ℝ) / ((d + m - 1 - j : ℕ) : ℝ)))
      atTop (𝓝 1) := by
    have hgen : ∀ (s : Finset ℕ), (∀ j ∈ s,
        Tendsto (fun d : ℕ =>
          ((2 * M * ((d - n) / (2 * M) - j) : ℕ) : ℝ) / ((d + m - 1 - j : ℕ) : ℝ))
          atTop (𝓝 1)) →
        Tendsto (fun d : ℕ => ∏ j ∈ s,
          (((2 * M * ((d - n) / (2 * M) - j) : ℕ) : ℝ) / ((d + m - 1 - j : ℕ) : ℝ)))
          atTop (𝓝 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp [tendsto_const_nhds]
      | @insert a s ha ih =>
        intro hs
        have h1 := hs a (mem_insert_self a s)
        have h2 := ih fun j hj => hs j (mem_insert_of_mem hj)
        simpa only [Finset.prod_insert ha, one_mul] using h1.mul h2
    exact hgen (Finset.range m) hterm_lim
  refine hprod_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (n + 2 * M * m)] with d hd
  exact (hfac_eq d hd).symm

/-- Section 10 odd-order Veronese theorem: for every `m >= 1` and fixed `0 < c < 2`,
`alpha_r = Theta_c(r)` uniformly for all `1 <= r <= c * choose (d + m - 1) m`
and all sufficiently large `d`. -/
theorem veronese_odd_below_two {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    ∃ C : ℕ, ∀ᶠ d : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ c * (Fintype.card (MonotoneTuple d m) : ℝ) →
      ((r : ℕ) : WithTop ℕ) < veroneseAlpha (2 * m + 1) d r ∧
      veroneseAlpha (2 * m + 1) d r ≤ ((C * r : ℕ) : WithTop ℕ) := by
  obtain ⟨a, ha, hratio⟩ := SecantThreshold.choose_ratio c hc2
  let M := (2 * a + 1).choose a
  let R := (2 * a).choose a
  have hM : 0 < M := Nat.choose_pos (by omega)
  have hM_real : (0 : ℝ) < M := by exact_mod_cast hM
  have hfrac_lt : c * (R : ℝ) / (M : ℝ) < 1 := (div_lt_one hM_real).mpr hratio
  have hdens := veronese_group_density m (2 * a + 1) M hm hM
  refine ⟨R + 1, ?_⟩
  filter_upwards [hdens.eventually (lt_mem_nhds hfrac_lt),
    eventually_ge_atTop (2 * a + 1 + 2 * M * m)] with d hratio_d hd_ge
  intro r hr1 hrc
  have hd1 : 1 ≤ d := by omega
  let g := (d - (2 * a + 1)) / (2 * M)
  have hfit : 2 * a + 1 + 2 * M * g ≤ d := by
    have hmul : 2 * M * g ≤ d - (2 * a + 1) := Nat.mul_div_le (d - (2 * a + 1)) (2 * M)
    omega
  have hD_eq : Fintype.card (MonotoneTuple d m) = (d + m - 1).choose m :=
    card_monotoneTuple_eq_choose d m hd1
  have hD_pos : (0 : ℝ) < ((d + m - 1).choose m : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ d + m - 1)
  have hr_lt : r * R < 2 * M ^ 2 * (g.choose m * (2 * M) ^ (m - 1)) := by
    have h1 : c * (R : ℝ) / (M : ℝ) <
        ((g.choose m * (2 * M) ^ m : ℕ) : ℝ) / (((d + m - 1).choose m : ℕ) : ℝ) := hratio_d
    have h2 : c * (R : ℝ) * (((d + m - 1).choose m : ℕ) : ℝ) <
        (M : ℝ) * ((g.choose m * (2 * M) ^ m : ℕ) : ℝ) := by
      have hmul := (div_lt_div_iff₀ hM_real hD_pos).mp h1
      linarith
    have hrc' : (r : ℝ) ≤ c * (((d + m - 1).choose m : ℕ) : ℝ) := by
      rwa [hD_eq] at hrc
    have h3 : (r : ℝ) * (R : ℝ) < (M : ℝ) * ((g.choose m * (2 * M) ^ m : ℕ) : ℝ) := by
      have : (r : ℝ) * (R : ℝ) ≤ c * (((d + m - 1).choose m : ℕ) : ℝ) * (R : ℝ) :=
        mul_le_mul_of_nonneg_right hrc' (Nat.cast_nonneg R)
      linarith
    have hpow : (2 * M) ^ m = (2 * M) * (2 * M) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    have hrhs_nat : M * (g.choose m * (2 * M) ^ m) =
        2 * M ^ 2 * (g.choose m * (2 * M) ^ (m - 1)) := by
      rw [hpow]; ring
    have h3' : ((r * R : ℕ) : ℝ) < ((M * (g.choose m * (2 * M) ^ m) : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul] using h3
    rw [hrhs_nat] at h3'
    exact_mod_cast h3'
  obtain ⟨P, hPne, hPEq⟩ := veronese_odd_koszul_finite hm ha hfit hr_lt
  constructor
  · by_contra hle
    push Not at hle
    have hlt : veroneseAlpha (2 * m + 1) d r < ((r + 1 : ℕ) : WithTop ℕ) :=
      lt_of_le_of_lt hle (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self r))
    obtain ⟨q, ⟨n, rfl, Q, hQne, hQEq⟩, hqn⟩ := sInf_lt_iff.mp hlt
    exact hQne (veronese_elementary (2 * m + 1) d r n
      (Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp hqn)) Q hQEq)
  · have hle : veroneseAlpha (2 * m + 1) d r ≤ ((r * R + 1 : ℕ) : WithTop ℕ) :=
      sInf_le ⟨r * R + 1, rfl, P, hPne, hPEq⟩
    refine hle.trans (WithTop.coe_le_coe.mpr ?_)
    nlinarith

end OddVeronese

end SecantCubic
