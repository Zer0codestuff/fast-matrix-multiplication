import SecantThreshold.Potential

noncomputable section
namespace SecantThreshold
open SecantDegree Filter Finset Topology
open scoped Classical

def Covers (p d r : ℕ) := ∀ (D : Fin 3 → ℕ), (∀ i, D i ≤ d) →
  ∀ f : Form D (Fin p), Diag univ f → f ≠ 0 → Survives f r

private theorem covers_exist (p d : ℕ) : ∃ r, Covers p d r := by
  refine ⟨p,fun D _ f hf hn => ?_⟩
  obtain ⟨L,hL,hc,he⟩ := (singletons _ p).extract (by simp) hf hn
  exact ⟨L,hL,hc.le,he⟩

/-- Worst least number of blocks over all nonzero polarized forms. -/
def W (p d : ℕ) := Nat.find (covers_exist p d)

theorem W_spec (p d : ℕ) : Covers p d (W p d) := Nat.find_spec (covers_exist _ _)

theorem W_le {p d r : ℕ} (h : Covers p d r) : W p d ≤ r :=
  Nat.find_min' (covers_exist p d) h

theorem W_no_equation {D : Fin 3 → ℕ} {d r p : ℕ} (hD : ∀ i, D i ≤ d)
    (hr : W p d ≤ r) : NoEquation D r p := by
  intro P hP
  obtain ⟨f,hf,he⟩ := polarization P hP.1
  by_cases hn : f = 0
  · apply MvPolynomial.funext
    intro v
    rw [← he,hn]
    simp [diagonal,ml]
  obtain ⟨L,hL,hc,ne⟩ := W_spec p d D hD f hf hn
  obtain ⟨z,v,hv⟩ := partition_witness hL hf ne (hc.trans hr)
  exact (hv ((he _).trans ((closure_iff P).mp hP.2 z v))).elim

def PotentialBound := ∀ q : ℝ, 1 < q → ∀ η : ℝ, 0 < η → ∃ p₀ : ℕ,
  ∀ p d : ℕ, (W p d : ℝ) ≤
    (2+η)*((d : ℝ) ^ (1-1/q) * (3*(p : ℝ)) ^ q⁻¹) + η*p + p₀

/-- Uniform epsilon formulation of (1). Includes the empty degree. -/
def LinearThreshold := ∀ K : ℝ, 0 ≤ K → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ d : ℕ in atTop, ∀ p : ℕ, (p : ℝ) ≤ K*d → (W p d : ℝ) ≤ (2+ε)*d

def Superlinear := ∀ c : ℝ, 2 < c → ∀ K : ℝ, 0 ≤ K →
  ∀ᶠ d : ℕ in atTop, ∀ p : ℕ, (p : ℝ) ≤ K*d → ∀ D : Fin 3 → ℕ,
    (∀ i, D i ≤ d) → NoEquation D ⌊c*d⌋₊ p

theorem double_limit (h : PotentialBound) : LinearThreshold := by
  intro K hK ε hε
  let C := 3*K+1
  have hc : 0 < C := by unfold C; positivity
  have ht : Tendsto (fun q : ℝ => (2+q⁻¹)*C^q⁻¹ + q⁻¹*K) atTop (𝓝 2) := by
    have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
    simpa using (((tendsto_const_nhds (x := (2 : ℝ))).add hi).mul
      ((tendsto_const_nhds (x := C)).rpow hi (.inl hc.ne'))).add (hi.mul_const K)
  obtain ⟨q,hq,hb⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (ht.eventually (gt_mem_nhds (show (2 : ℝ) < 2+ε/2 by linarith)))).exists
  have hq0 : 0 < q := by linarith
  obtain ⟨p₀,hp⟩ := h q hq q⁻¹ (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((p₀ : ℝ)/(ε/2)))] with d hd
  intro p hpk
  change (p₀ : ℝ)/(ε/2) < d at hd
  have hd0 : 0 < (d : ℝ) := lt_of_le_of_lt (by positivity) hd
  have cap : (d : ℝ) ^ (1-1/q) * (3*(p : ℝ)) ^ q⁻¹ ≤ C ^ q⁻¹ * d := by
    calc
      _ ≤ (d : ℝ) ^ (1-1/q) * (C*d) ^ q⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        unfold C
        linarith
      _ = _ := by
        rw [Real.mul_rpow hc.le hd0.le, mul_left_comm,← Real.rpow_add hd0,
          show 1 - 1/q + q⁻¹ = 1 by rw [one_div];ring,Real.rpow_one]
  have h0 := (div_lt_iff₀ (by positivity : 0 < ε/2)).mp hd
  change (2+q⁻¹)*C^q⁻¹ + q⁻¹*K < 2+ε/2 at hb
  linarith only [hp p d,mul_lt_mul_of_pos_right hb hd0,h0,
    mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ 2+q⁻¹),
    mul_le_mul_of_nonneg_left hpk (by positivity : 0 ≤ q⁻¹)]

theorem above_two (h : LinearThreshold) : Superlinear := by
  intro c hc K hk
  filter_upwards [h K hk (c-2) (by linarith)] with d hd
  intro p hp D hD
  apply W_no_equation hD
  apply Nat.le_floor
  convert hd p hp using 1
  ring

private theorem cover_budget {T : Type} [Fintype T] {D : Fin 3 → ℕ} {f : Form D T}
    {a : ℕ} {A : Finset T} {L} (c : Cover A L) (hn : projections L f ≠ 0)
    (hz : ∀ S ⊆ A, S.card = a+1 → project S f = 0) : A.card ≤ a*L.length := by
  have zero (S : Finset T) : project S (0 : Form D T) = 0 := by
    funext x
    simp [project]
  induction c generalizing f with
  | nil => simp
  | @cons S A L hs _ ih =>
    have hS : S.card ≤ a := by
      by_contra! h
      obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (show a+1 ≤ S.card from h)
      have e : project S f = 0 := by rw [← project_absorb hu, hz U (hu.trans hs) hc,zero]
      apply hn
      change projections L (project S f) = 0
      rw [e]
      clear ih
      generalize L = l
      induction l with
      | nil => rfl
      | cons s l ihl =>
        change projections l (project s (0 : Form D T)) = 0
        rw [zero,ihl]
    have tail := ih (f := project S f) hn (fun U hu hc => by
      have dis : Disjoint U S := disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (hu hi)).2 hi'
      rw [project_commute dis,hz U (hu.trans sdiff_subset) hc,zero])
    rw [card_sdiff_of_subset hs] at tail
    rw [List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem pure_budget {d p a : ℕ} {D : Fin 3 → ℕ} (hd : ∀ i, D i ≤ d)
    {f : Form D (Fin p)} (hf : Diag univ f) (hn : f ≠ 0) (hz : Killed (a+1) f) :
    p ≤ a * W p d ∧ p ≤ a*(1+2*d) + a^2*d := by
  obtain ⟨L,hL,hc,ne⟩ := W_spec p d _ hd f hf hn
  constructor
  · simpa using (cover_budget hL ne (fun S _ hs => killed_project hz S hs)).trans
      (Nat.mul_le_mul_left a hc)
  · by_contra! hp
    obtain ⟨S,_,hs,hsn⟩ := two_bank_bounded 0 (fun i _ => hd i) (hd 0) hf hn a
      (by simpa using hp)
    exact hsn (killed_project hz S hs)

theorem pure_power_limsup (h : LinearThreshold) (a : ℕ) (ha : 1 ≤ a)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ p : ℕ, ∀ D : Fin 3 → ℕ, (∀ i, D i ≤ d) →
      ∀ f : Form D (Fin p), Diag univ f → f ≠ 0 → Killed (a+1) f →
        (p : ℝ) ≤ (2*(a : ℝ)+ε)*d := by
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast ha
  filter_upwards [h (↑(3*a+a^2 : ℕ)) (by positivity) (ε/a) (by positivity),
    eventually_ge_atTop 1] with d hd hd1
  intro p D hD f hf hn hz
  obtain ⟨bp,bk⟩ := pure_budget hD hf hn hz
  have le : p ≤ (3*a+a^2)*d := by nlinarith
  have hi := hd p (by exact_mod_cast le)
  calc
    _ ≤ (a : ℝ)*W p d := by exact_mod_cast bp
    _ ≤ (a : ℝ)*((2+ε/a)*d) := by gcongr
    _ = _ := by field_simp
end SecantThreshold
