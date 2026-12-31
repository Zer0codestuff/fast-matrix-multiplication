import Mathlib

open Finset
open scoped BigOperators

namespace Tuza

noncomputable section

variable {n : ℕ}

def deg (J : Fin n → Fin n → Prop) [DecidableRel J] (v : Fin n) : ℕ :=
  (Finset.univ.filter (J v)).card

def highCore (r m : ℕ) (J : Fin n → Fin n → Prop) [DecidableRel J] : Finset (Fin n) :=
  Finset.univ.filter (fun v => n^2 < 100*r^4*m*deg J v)

private theorem two_cylinder_card {r n : ℕ} (i j : Fin r) (hij : i ≠ j)
    (P : Finset (Fin n × Fin n)) :
    ((Finset.univ : Finset (Fin r → Fin n)).filter (fun t => (t i, t j) ∈ P)).card
      ≤ P.card * n^(r-2) := by
  classical
  let S := (Finset.univ : Finset (Fin r)).erase i |>.erase j
  let A := (Finset.univ : Finset (Fin r → Fin n)).filter (fun t => (t i, t j) ∈ P)
  let f : (↑A) → (↑P) × (↑S → Fin n) := fun t =>
    (⟨(t.1 i, t.1 j), (Finset.mem_filter.mp t.2).2⟩, fun k => t.1 k.1)
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    funext k
    by_cases hki : k = i
    · subst k
      exact congrArg (fun z : (↑P) × (↑S → Fin n) => z.1.1.1) hab
    by_cases hkj : k = j
    · subst k
      exact congrArg (fun z : (↑P) × (↑S → Fin n) => z.1.1.2) hab
    · have hk : k ∈ S := by simp [S, hki, hkj]
      exact congrArg (fun z : (↑P) × (↑S → Fin n) => z.2 ⟨k,hk⟩) hab
  have hcard := Fintype.card_le_of_injective f hf
  have hj : j ∈ (Finset.univ : Finset (Fin r)).erase i := by simp [Ne.symm hij]
  have hS : S.card = r-2 := by
    rw [show S = ((Finset.univ : Finset (Fin r)).erase i).erase j from rfl,
      Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
    omega
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hS] at hcard
  exact hcard

private theorem one_cylinder_card {r n : ℕ} (i : Fin r) (Q : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin r → Fin n)).filter (fun t => t i ∈ Q)).card
      ≤ Q.card * n^(r-1) := by
  classical
  let S := (Finset.univ : Finset (Fin r)).erase i
  let A := (Finset.univ : Finset (Fin r → Fin n)).filter (fun t => t i ∈ Q)
  let f : (↑A) → (↑Q) × (↑S → Fin n) := fun t =>
    (⟨t.1 i, (Finset.mem_filter.mp t.2).2⟩, fun k => t.1 k.1)
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    funext k
    by_cases hki : k = i
    · subst k
      exact congrArg (fun z : (↑Q) × (↑S → Fin n) => z.1.1) hab
    · have hk : k ∈ S := by simp [S, hki]
      exact congrArg (fun z : (↑Q) × (↑S → Fin n) => z.2 ⟨k,hk⟩) hab
  have hcard := Fintype.card_le_of_injective f hf
  have hS : S.card = r-1 := by
    rw [show S = (Finset.univ : Finset (Fin r)).erase i from rfl,
      Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hS] at hcard
  exact hcard


/-- Counting every tuple with replacement, including repeated positions. -/
private theorem cylinder_cover_inequality {r n : ℕ} (hr : 2 ≤ r) (hn : 0 < n)
    (P : Finset (Fin n × Fin n)) (Q : Finset (Fin n))
    (hcover : ∀ t : Fin r → Fin n,
      (∃ i j, i ≠ j ∧ (t i, t j) ∈ P) ∨ ∃ i, t i ∈ Q) :
    n^2 ≤ r^2 * P.card + r * Q.card * n := by
  classical
  let U := (Finset.univ : Finset (Fin r × Fin r)).filter (fun ij => ij.1 ≠ ij.2)
  let F : Fin r × Fin r → Finset (Fin r → Fin n) := fun ij =>
    Finset.univ.filter (fun t => (t ij.1, t ij.2) ∈ P)
  let G : Fin r → Finset (Fin r → Fin n) := fun i =>
    Finset.univ.filter (fun t => t i ∈ Q)
  have hs : (Finset.univ : Finset (Fin r → Fin n)) ⊆
      U.biUnion F ∪ (Finset.univ : Finset (Fin r)).biUnion G := by
    intro t ht
    apply Finset.mem_union.mpr
    rcases hcover t with ⟨i,j,hij,hP⟩ | ⟨i,hQ⟩
    · left
      exact Finset.mem_biUnion.mpr ⟨(i,j), by simp [U,hij], by simp [F,hP]⟩
    · right
      exact Finset.mem_biUnion.mpr ⟨i, by simp, by simp [G,hQ]⟩
  have hF : (U.biUnion F).card ≤ r^2 * (P.card * n^(r-2)) := by
    calc
      _ ≤ ∑ ij ∈ U, (F ij).card := Finset.card_biUnion_le
      _ ≤ ∑ _ij ∈ U, P.card*n^(r-2) := Finset.sum_le_sum (by
        intro ij hij
        exact two_cylinder_card ij.1 ij.2 (Finset.mem_filter.mp hij).2 P)
      _ = U.card * (P.card*n^(r-2)) := Finset.sum_const_nat (by simp)
      _ ≤ r^2 * (P.card*n^(r-2)) := Nat.mul_le_mul_right _ (by
        have hu := Finset.card_le_card (Finset.filter_subset (fun ij : Fin r × Fin r => ij.1 ≠ ij.2) Finset.univ)
        simpa [U, pow_two] using hu)
  have hG : ((Finset.univ : Finset (Fin r)).biUnion G).card ≤ r * (Q.card * n^(r-1)) := by
    calc
      _ ≤ ∑ i : Fin r, (G i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin r, Q.card*n^(r-1) := Finset.sum_le_sum (by
        intro i hi
        exact one_cylinder_card i Q)
      _ = r * (Q.card*n^(r-1)) := by simp
  have htotal : n^r ≤ r^2 * (P.card * n^(r-2)) + r * (Q.card*n^(r-1)) := by
    calc
      _ = (Finset.univ : Finset (Fin r → Fin n)).card := by simp
      _ ≤ (U.biUnion F ∪ (Finset.univ : Finset (Fin r)).biUnion G).card := Finset.card_le_card hs
      _ ≤ (U.biUnion F).card + ((Finset.univ : Finset (Fin r)).biUnion G).card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add hF hG
  have hp : n^r = n^2 * n^(r-2) := by
    rw [←pow_add, show 2+(r-2)=r by omega]
  have hp' : n^(r-1) = n*n^(r-2) := by
    calc
      _ = n^(1+(r-2)) := by congr 1; omega
      _ = _ := by rw [pow_add, pow_one]
  have hc : n^2*n^(r-2) ≤ (r^2*P.card + r*Q.card*n)*n^(r-2) := by
    rw [hp,hp'] at htotal
    rw [Nat.add_mul]
    simpa only [Nat.mul_assoc] using htotal
  exact Nat.le_of_mul_le_mul_right hc (Nat.pow_pos hn)

/-- Add all possible ordered collision, adjacency, and low-neighbor pairs. -/
private theorem incidence_cover_inequality {r n m : ℕ} (hr : 2 ≤ r) (hn : 0 < n)
    (J : Fin n → Fin n → Prop) [DecidableRel J] (Q : Finset (Fin n))
    (hcover : ∀ t : Fin r → Fin n, Function.Injective t →
       (∃ i j, i ≠ j ∧ J (t i) (t j)) ∨
       (∃ i j v, i ≠ j ∧ J v (t i) ∧ J v (t j) ∧ v ∉ highCore r m J) ∨
       ∃ i, t i ∈ Q) :
    n^2 ≤ r^2 * (n + (∑ v, deg J v) +
      ∑ v ∈ (Finset.univ.filter (fun v => v ∉ highCore r m J)), (deg J v)^2)
      + r * Q.card * n := by
  classical
  let N : Fin n → Finset (Fin n) := fun v => Finset.univ.filter (J v)
  let low := Finset.univ.filter (fun v => v ∉ highCore r m J)
  let D := (Finset.univ : Finset (Fin n)).image (fun v => (v,v))
  let E := (Finset.univ : Finset (Fin n)).biUnion (fun v => ({v} : Finset (Fin n)) ×ˢ N v)
  let W := low.biUnion (fun v => N v ×ˢ N v)
  let P := D ∪ E ∪ W
  have hP : P.card ≤ n + (∑ v, deg J v) + ∑ v ∈ low, (deg J v)^2 := by
    have hD : D.card ≤ n := by
      simpa [D] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
        (f := fun v => (v,v)))
    have hE : E.card ≤ ∑ v, deg J v := by
      have h := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin n)))
        (t := fun v => ({v} : Finset (Fin n)) ×ˢ N v)
      simpa [E, N, deg, Finset.card_product] using h
    have hW : W.card ≤ ∑ v ∈ low, (deg J v)^2 := by
      have h := Finset.card_biUnion_le (s := low) (t := fun v => N v ×ˢ N v)
      simpa [W, N, deg, Finset.card_product, pow_two] using h
    calc
      _ ≤ (D∪E).card + W.card := Finset.card_union_le _ _
      _ ≤ D.card + E.card + W.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add hD hE) hW
  have hall : ∀ t : Fin r → Fin n,
      (∃ i j, i ≠ j ∧ (t i,t j) ∈ P) ∨ ∃ i, t i ∈ Q := by
    intro t
    by_cases ht : Function.Injective t
    · rcases hcover t ht with ⟨i,j,hij,hJ⟩ | ⟨i,j,v,hij,hi,hj,hv⟩ | hQ
      · left
        refine ⟨i,j,hij, Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ?_)))⟩
        exact Finset.mem_biUnion.mpr ⟨t i, by simp, by simp [N,hJ]⟩
      · left
        refine ⟨i,j,hij, Finset.mem_union.mpr (Or.inr ?_)⟩
        exact Finset.mem_biUnion.mpr ⟨v, by simp [low,hv], by simp [N,hi,hj]⟩
      · exact Or.inr hQ
    · obtain ⟨i,j,heq,hij⟩ := Function.not_injective_iff.mp ht
      left
      refine ⟨i,j,hij, Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ?_)))⟩
      exact Finset.mem_image.mpr ⟨t i, by simp, by rw [heq]⟩
  exact (cylinder_cover_inequality hr hn P Q hall).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hP) _)

/-- Integer-power form of the cylinder-count lower bound. No numerical roots are needed. -/
theorem tuple_cover_power {r n m L : ℕ} (hr : 3 ≤ r) (hn : r ≤ n)
    (hm : 0 < m) (hL : 1 ≤ L)
    (J : Fin n → Fin n → Prop) [DecidableRel J] (Q : Finset (Fin n))
    (hdeg : ∑ v, deg J v ≤ r^2*m)
    (hQ : Q.card ≤ r*(highCore r m J).card^L)
    (hcover : ∀ t : Fin r → Fin n, Function.Injective t →
       (∃ i j, i ≠ j ∧ J (t i) (t j)) ∨
       (∃ i j v, i ≠ j ∧ J v (t i) ∧ J v (t j) ∧ v ∉ highCore r m J) ∨
       ∃ i, t i ∈ Q) :
    n^(2*L+1) ≤ (1000*r^6*m)^(2*L) := by
  classical
  let C := highCore r m J
  let low := Finset.univ.filter (fun v => v ∉ C)
  let S := ∑ v, deg J v
  let W := ∑ v ∈ low, (deg J v)^2
  let B := 1000*r^6*m
  have hrpos : 0 < r := by omega
  have hnpos : 0 < n := by omega
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hS : S ≤ r^2*m := hdeg
  have hCsum : (∑ v ∈ C, deg J v) ≤ S := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) (by intros; positivity)
  have hlowsum : (∑ v ∈ low, deg J v) ≤ S := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ low) (by intros; positivity)
  by_contra! hbad
  change B^(2*L) < n^(2*L+1) at hbad
  have hBn : B < n^2 := by
    by_contra! h
    have ha : n^(2*L+1) ≤ n^(2*(2*L)) := Nat.pow_le_pow_right hnpos (by omega)
    rw [pow_mul] at ha
    exact (not_lt_of_ge (ha.trans (Nat.pow_le_pow_left h (2*L)))) hbad
  have hsmall : 10*r^2 < n := by
    by_contra! h
    have hcoeff : (10*r^2)^2 ≤ B := by
      calc
        _ = 100*r^4 := by ring
        _ ≤ 1000*r^6 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hrpos (by decide))
        _ = 1000*r^6*1 := by ring
        _ ≤ B := Nat.mul_le_mul_left _ (by omega : 1 ≤ m)
    exact (not_lt_of_ge ((Nat.pow_le_pow_left h 2).trans hcoeff)) hBn
  have hA : C.card*n^2 ≤ 100*r^6*m^2 := by
    calc
      _ = ∑ _v ∈ C, n^2 := (Finset.sum_const_nat (by simp)).symm
      _ ≤ ∑ v ∈ C, 100*r^4*m*deg J v := Finset.sum_le_sum (by
        intro v hv
        exact (Finset.mem_filter.mp hv).2.le)
      _ = (100*r^4*m)*(∑ v ∈ C, deg J v) := by rw [Finset.mul_sum]
      _ ≤ (100*r^4*m)*S := Nat.mul_le_mul_left _ hCsum
      _ ≤ (100*r^4*m)*(r^2*m) := Nat.mul_le_mul_left _ hS
      _ = _ := by ring
  have hZ : (10000*r^6*C.card)*n^2 ≤ B^2 := by
    calc
      _ = (10000*r^6)*(C.card*n^2) := by ring
      _ ≤ (10000*r^6)*(100*r^6*m^2) := Nat.mul_le_mul_left _ hA
      _ = _ := by dsimp [B]; ring
  have hCpow : (10000*r^6*C.card)^L * n^(2*L) < n * n^(2*L) := by
    calc
      _ = ((10000*r^6*C.card)*n^2)^L := by rw [pow_mul, ←mul_pow]
      _ ≤ (B^2)^L := Nat.pow_le_pow_left hZ L
      _ = B^(2*L) := by rw [pow_mul]
      _ < n^(2*L+1) := hbad
      _ = n*n^(2*L) := by rw [pow_succ, Nat.mul_comm]
  have hCsmall : (10000*r^6*C.card)^L < n := Nat.lt_of_mul_lt_mul_right hCpow
  have hbase : 10*r^2 ≤ (10000*r^6)^L := by
    calc
      _ ≤ 10000*r^6 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hrpos (by decide))
      _ = (10000*r^6)^1 := by rw [pow_one]
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) hL
  have hQsmall : 10*r*Q.card < n := by
    calc
      _ ≤ 10*r*(r*C.card^L) := Nat.mul_le_mul_left _ hQ
      _ = 10*r^2*C.card^L := by ring
      _ ≤ (10000*r^6)^L*C.card^L := Nat.mul_le_mul_right _ hbase
      _ = (10000*r^6*C.card)^L := by rw [←mul_pow]
      _ < _ := hCsmall
  have hlow : (100*r^4*m)*W ≤ n^2*S := by
    calc
      _ = ∑ v ∈ low, (100*r^4*m)*(deg J v)^2 := by dsimp [W]; rw [Finset.mul_sum]
      _ ≤ ∑ v ∈ low, n^2*deg J v := Finset.sum_le_sum (by
        intro v hv
        have hv' : v ∉ C := (Finset.mem_filter.mp hv).2
        have hvle : 100*r^4*m*deg J v ≤ n^2 := by
          by_contra! hh
          exact hv' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
        calc
          _ = (100*r^4*m*deg J v)*deg J v := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hvle)
      _ = n^2*(∑ v ∈ low, deg J v) := by rw [Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ hlowsum
  have hWscale : 100*r^2*W ≤ n^2 := by
    apply Nat.le_of_mul_le_mul_right (c := r^2*m) ?_ (by positivity)
    calc
      _ = (100*r^4*m)*W := by ring
      _ ≤ n^2*S := hlow
      _ ≤ _ := Nat.mul_le_mul_left _ hS
  have hCol : 10*r^2*n ≤ n^2 := by
    calc
      _ ≤ n*n := Nat.mul_le_mul_right _ hsmall.le
      _ = _ := by ring
  have hAdj : 10*r^2*S ≤ n^2 := by
    calc
      _ ≤ 10*r^2*(r^2*m) := Nat.mul_le_mul_left _ hS
      _ = (10*r^4)*m := by ring
      _ ≤ B := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hrpos (by decide)))
      _ ≤ _ := hBn.le
  have hCommon : 10*r^2*W ≤ n^2 := by
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (r^2) (by decide : 10 ≤ 100))).trans hWscale
  have hSupport : 10*r*Q.card*n ≤ n^2 := by
    calc
      _ ≤ n*n := Nat.mul_le_mul_right _ hQsmall.le
      _ = _ := by ring
  have hcnt : n^2 ≤ r^2*(n+S+W)+r*Q.card*n :=
    incidence_cover_inequality (by omega : 2 ≤ r) hnpos J Q hcover
  have hcomb : 10*n^2 ≤ 10*r^2*n + 10*r^2*S + 10*r^2*W + 10*r*Q.card*n := by
    calc
      _ ≤ 10*(r^2*(n+S+W)+r*Q.card*n) := Nat.mul_le_mul_left _ hcnt
      _ = _ := by ring
  have hn2 : 0 < n^2 := by positivity
  omega

end
end Tuza

#print axioms Tuza.tuple_cover_power
