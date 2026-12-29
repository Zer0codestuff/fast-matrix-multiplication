import SecantThreshold.Truncation
import SecantDegree.SubDense
import Mathlib.Analysis.MeanInequalities

noncomputable section
namespace SecantThreshold
open SecantDegree Finset Filter Topology
open scoped Classical

def Rq {I : Type} (q : ℝ) (s : Finset I) (n : I → ℝ) := (∑ i ∈ s, (n i) ^ q) ^ q⁻¹

theorem power_mass_bound {I : Type} (s : Finset I) (n : I → ℝ) {d q : ℝ} (hq : 1 < q)
    (_hd : 0 ≤ d) (hn : ∀ i ∈ s, 0 ≤ n i) (h : ∀ i ∈ s, n i ≤ d) :
    ∑ i ∈ s, n i ^ q ≤ d ^ (q-1) * ∑ i ∈ s, n i := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi0 := hn i hi
  by_cases hz : n i = 0
  · simp [hz,Real.zero_rpow (show q ≠ 0 by linarith)]
  have he : n i ^ q = n i ^ (q-1) * n i := by
    rw [Real.rpow_sub_one hz, div_mul_cancel₀ _ hz]
  rw [he]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hi0 (h i hi) (by linarith)) hi0

theorem potential_cap {I : Type} (s : Finset I) (n : I → ℝ) {d q p : ℝ} (hq : 1 < q)
    (hd : 0 ≤ d) (hn : ∀ i ∈ s, 0 ≤ n i) (h : ∀ i ∈ s, n i ≤ d)
    (hp : ∑ i ∈ s, n i = 3*p) :
    Rq q s n ≤ d ^ (1 - 1/q) * (3*p) ^ q⁻¹ := by
  have pos : 0 ≤ ∑ i ∈ s, n i := sum_nonneg hn
  have hq0 : 0 < q := by linarith
  have le := Real.rpow_le_rpow (sum_nonneg fun i hi => Real.rpow_nonneg (hn i hi) q)
    (power_mass_bound s n hq hd hn h) (inv_nonneg.mpr hq0.le)
  rw [Real.mul_rpow (by positivity) pos, ← Real.rpow_mul hd, hp,
    show (q-1)*q⁻¹ = 1 - 1/q by field_simp] at le
  exact le

theorem uniform_tail (n : ℕ → ℝ) (hn : ∀ i, 0 ≤ n i) (ho : Antitone n)
    (hm : ∀ s : Finset ℕ, ∑ i ∈ s, n i ≤ 1) (L : ℕ) {q : ℝ} (hq : 1 < q)
    (s : Finset ℕ) (hs : ∀ i ∈ s, L ≤ i) :
    ∑ i ∈ s, n i ^ q ≤ ((L : ℝ)+1) ^ (1-q) := by
  have hl : n L ≤ ((L : ℝ)+1)⁻¹ := by
    have le := (sum_le_sum (s := range (L+1)) (f := fun _ => n L)
      (fun i hi => ho (Nat.le_of_lt_succ (mem_range.mp hi)))).trans (hm _)
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at le
    rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
    exact le
  apply (power_mass_bound s n hq (by positivity : 0 ≤ ((L : ℝ)+1)⁻¹)
    (fun i _ => hn i) (fun i hi => (ho (hs i hi)).trans hl)).trans
  rw [Real.inv_rpow (by positivity),show 1-q = -(q-1) by ring,Real.rpow_neg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (hm s)

/-- Simultaneous diagonal invariant on the three height alphabets. -/
structure State where
  p : ℕ
  n : Letter → ℕ
  sorted : ∀ a, Antitone (fun j => n (a,j))
  total : ∀ a, ∑ j ∈ range p, n (a,j) = p
  outside : ∀ a j, p ≤ j → n (a,j) = 0
  f : Form (fun a => n (a,0)) (Fin p)
  diag : Diag univ f
  ne : f ≠ 0

def Survives {d : Fin 3 → ℕ} {p : ℕ} (f : Form d (Fin p)) (r : ℕ) :=
  ∃ L, Cover univ L ∧ L.length ≤ r ∧ projections L f ≠ 0

namespace State
variable (u : State)
def R (q : ℝ) := Rq q (headSet u.p) (fun i => (u.n i : ℝ))
def profile (i : Letter) := (u.n i : ℝ) / u.p
def bounded (d : ℕ) := ∀ i : Fin 3, u.n (i,0) ≤ d

theorem total_mass : ∑ i ∈ headSet u.p, (u.n i : ℝ) = 3*(u.p : ℝ) := by
  rw [← Nat.cast_sum, headSet, sum_product]
  simp [u.total]

theorem cap {d : ℕ} (hd : u.bounded d) {q : ℝ} (hq : 1 < q) :
    u.R q ≤ (d : ℝ) ^ (1 - 1/q) * (3*(u.p : ℝ)) ^ q⁻¹ :=
  potential_cap _ _ hq (Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _)
    (fun i _ => Nat.cast_le.mpr ((u.sorted i.1 (Nat.zero_le i.2)).trans (hd i.1))) u.total_mass

theorem n_le (i : Letter) : u.n i ≤ u.p := by
  by_cases h : i.2 < u.p
  · exact (single_le_sum (f := fun j => u.n (i.1,j)) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr h)).trans_eq (u.total i.1)
  · rw [show u.n i = 0 from u.outside _ _ (by omega)]
    exact Nat.zero_le _

theorem profile_mem (i : Letter) : u.profile i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold profile
  refine ⟨by positivity,?_⟩
  rcases Nat.eq_zero_or_pos u.p with h|h
  · simp [h]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (u.n_le i)) (by positivity)

/-- Concrete support needed for a step. Each surviving tail partition lifts
through this block, including all previous type selections. -/
def Tail (S : Finset (Fin u.p)) (v : State) : Prop :=
  S.Nonempty ∧ project S u.f ≠ 0 ∧ v.p + S.card = u.p ∧
  (∀ i, v.n i ≤ u.n i ∧ u.n i ≤ v.n i + 1) ∧
  ∀ r, Survives v.f r → ∃ L, Cover univ (S :: L) ∧ L.length ≤ r ∧
    projections L (project S u.f) ≠ 0

def Paid (q η : ℝ) := ∃ S v, u.Tail S v ∧
  1 ≤ (2+η)*(u.R q - v.R q) + η*S.card

theorem R_mono {S v} (h : u.Tail S v) {q : ℝ} (hq : 1 < q) : v.R q ≤ u.R q := by
  have hp := h.2.2.1
  have hq0 : 0 ≤ q := by linarith
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact (sum_le_sum (s := headSet v.p) fun i _ =>
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (h.2.2.2.1 i).1) hq0).trans
    (sum_le_sum_of_subset_of_nonneg (head_mono (by omega)) fun i _ _ => by positivity)

theorem telescope (valid : State → Prop) {p₀ : ℕ} {q η : ℝ} (hη : 0 < η) (_hq : 1 < q)
    (pay : ∀ s, valid s → p₀ ≤ s.p → ∃ S v, s.Tail S v ∧ valid v ∧
      1 ≤ (2+η)*(s.R q - v.R q) + η*S.card)
    (hu : valid u) : ∃ r, Survives u.f r ∧ (r : ℝ) ≤ (2+η)*u.R q + η*u.p + p₀ := by
  induction u using WellFounded.induction (measure (fun s : State => s.p)).wf with
  | h u ih =>
    by_cases small : u.p < p₀
    · obtain ⟨L,hL,hc,hn⟩ := (singletons _ u.p).extract (by simp) u.diag u.ne
      have nn : 0 ≤ (2+η)*u.R q + η*u.p := by unfold R Rq; positivity
      exact ⟨u.p,⟨L,hL,hc.le,hn⟩,(Nat.cast_le.mpr small.le).trans (le_add_of_nonneg_left nn)⟩
    obtain ⟨S,v,ht,hv,hb⟩ := pay u hu (by omega)
    obtain ⟨hn,_,hp,_,lift⟩ := ht
    have pos := card_pos.mpr hn
    obtain ⟨r,hr,le⟩ := ih v (show v.p < u.p by omega) hv
    obtain ⟨L,hl,hc,ne⟩ := lift r hr
    refine ⟨r+1,⟨S::L,hl,by simpa using hc,ne⟩,?_⟩
    rw [← hp,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    linarith only [hb,le]

theorem zero_profile_step {q η : ℝ} (hq : 1 < q) (hη : 0 < η) (a D : ℕ)
    (ha : 1 ≤ η * ((a : ℝ)+1)) (hd : u.bounded D)
    (hp : a*(1+2*D) + a^2*D < u.p)
    (branch : ∀ S : Finset (Fin u.p), S.Nonempty → project S u.f ≠ 0 → ∃ v, u.Tail S v) :
    u.Paid q η := by
  obtain ⟨S,_,hc,hn⟩ := two_bank_bounded 0 (fun i _ => hd i) (hd 0) u.diag u.ne a
    (by simpa using hp)
  obtain ⟨v,hv⟩ := branch S (card_pos.mp (by omega)) hn
  refine ⟨S,v,hv,?_⟩
  rw [hc,Nat.cast_add,Nat.cast_one]
  exact ha.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (sub_nonneg.mpr (u.R_mono hv hq))))

end State
end SecantThreshold
