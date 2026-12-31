module

public import BinaryMatroid.Noise
public import Lemmata.BoundedIndependence.FixedHost.Analysis.Energy
public import Lemmata.BoundedIndependence.FixedHost.Analysis.Tensor

@[expose] public section
noncomputable section
namespace BinaryMatroid.Walsh
open Finset Lemmata.BoundedIndependence.FixedHost

variable {n k : ℕ} {X : Type}

def bit : Bit ≃ Bool where
  toFun b := decide (b = 1)
  invFun b := if b then 1 else 0
  left_inv := by decide
  right_inv := by decide

def bits (n : ℕ) : Cube n ≃ Rank.Cube (Fin n) :=
  Equiv.piCongrRight fun _ => bit

def pull (f : Cube n → ℝ) : Rank.Field (Fin n) := fun x => f ((bits n).symm x)

/-- A permutation of the source flips a chosen coordinate on the tested subset. -/
theorem uniform [Fintype X] {φ : X → Cube n} (h : KWise k φ) :
    Rank.UniformTo (fun x => bits n (φ x)) k := by
  intro S hs hk
  obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp hs
  let neg : Equiv.Perm Bool := ⟨Bool.not,Bool.not,by decide,by decide⟩
  let π : Equiv.Perm (↥S → Bit) := Equiv.piCongrRight fun j =>
    if j.val = i then ((bit.trans neg).trans bit.symm) else Equiv.refl _
  obtain ⟨τ,hτ⟩ := (h S (by simpa using hk)).lift π
  apply Rank.char_zero _ _ τ
  intro x
  have e := Rank.Fourth.chi_flip i S (bits n (φ x))
  rw [ite_eq_left hi] at e
  rw [← e]
  apply Finset.prod_congr rfl
  intro j hj
  have he := congrFun (hτ x) ⟨j,hj⟩
  change φ (τ x) j = _ at he
  change Rank.sign (bit (φ (τ x) j)) = Rank.sign (Rank.Fourth.flip i (bits n (φ x)) j)
  rw [he]
  by_cases hji : j = i <;> simp [π,Equiv.piCongrRight,restrictWord,Rank.Fourth.flip,bits,hji,neg]

theorem bit_moment (r : ℝ) (v : Bit) :
    ∑ u, kernel r v u * Rank.sign (bit u) = r * Rank.sign (bit v) := by
  have eq : (univ : Finset Bit) = {0,1} := by decide
  have hv : v = 0 ∨ v = 1 := by revert v; decide
  rcases hv with rfl | rfl <;> simp [eq,kernel,bit,Rank.sign] <;> ring

/-- The project kernel acts diagonally on every Walsh character. -/
theorem character (r : ℝ) (v : Cube n) (S : Finset (Fin n)) :
    noise r v (fun u => Rank.chi S (bits n u)) = r^S.card * Rank.chi S (bits n v) := by
  let g (i : Fin n) (u : Bit) :=
    kernel r (v i) u * (if i ∈ S then Rank.sign (bit u) else 1)
  have gs (i : Fin n) : ∑ u, g i u =
      if i ∈ S then r * Rank.sign (bit (v i)) else 1 := by
    by_cases hi : i ∈ S
    · simp [g,hi,bit_moment]
    · simp [g,hi,kernel_sum]
  calc
    _ = ∑ u : Cube n, ∏ i, g i (u i) := by
      rw [noise_apply]
      apply sum_congr rfl
      intro u _
      simp only [g, prod_mul_distrib, prod_ite_mem, univ_inter, Rank.chi]
      rfl
    _ = ∏ i, ∑ u, g i u := (Fintype.prod_sum g).symm
    _ = _ := by simp [gs, prod_ite_mem, prod_mul_distrib, Rank.chi, bits]

/-- Equality holds for every function and every real parameter. -/
theorem noise_eq (r : ℝ) (v : Cube n) (f : Cube n → ℝ) :
    noise r v f = Rank.noise r (pull f) (bits n v) := by
  have expand : f = ∑ S : Finset (Fin n), Rank.coeff id (pull f) S •
      (fun u => Rank.chi S (bits n u)) := by
    funext u
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Rank.expansion]
    simp [pull]
  conv => lhs; rw [expand,map_sum]
  simp only [map_smul,smul_eq_mul,character,Rank.noise,Rank.poly,Rank.all_low,Rank.damp]
  exact sum_congr rfl fun _ _ => by ring

end BinaryMatroid.Walsh
