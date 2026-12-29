import SecantThreshold.Bounds

noncomputable section
namespace SecantThreshold
open SecantDegree Filter Finset Topology
open scoped Classical

def weight (α : Letter → ℝ) (ρ q : ℝ) (i : Letter) := (α i / ρ) ^ (q-1)

theorem weighted_profile {α : Letter → ℝ} {q ρ : ℝ} (hq : 1 < q) (hp : 0 < ρ)
    (ha : ∀ i, 0 ≤ α i)
    (hρ : Tendsto (fun L => ∑ i ∈ headSet L, α i ^ q) atTop (𝓝 (ρ^q))) :
    Tendsto (fun L => ∑ i ∈ headSet L, weight α ρ q i * α i) atTop (𝓝 ρ) := by
  have he (i) : weight α ρ q i * α i = α i ^ q / ρ ^ (q-1) := by
    unfold weight
    rw [Real.div_rpow (ha i) hp.le,div_mul_eq_mul_div]
    by_cases hz : α i = 0
    · simp [hz, Real.zero_rpow (by linarith : q ≠ 0)]
    rw [Real.rpow_sub_one hz, div_mul_cancel₀ _ hz]
  simp_rw [he,← sum_div]
  have h := hρ.div_const (ρ ^ (q-1))
  rwa [show ρ^q / ρ^(q-1) = ρ by rw [Real.rpow_sub_one hp.ne']; field_simp] at h

theorem limit_radius (u : ℕ → State) (hp : Tendsto (fun j => (u j).p) atTop atTop)
    {α : Letter → ℝ} (hc : ∀ i, Tendsto (fun j => (u j).profile i) atTop (𝓝 (α i)))
    {q : ℝ} (hq : 1 < q) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ (∀ i, α i ≤ ρ) ∧
      Tendsto (fun L => ∑ i ∈ headSet L, α i ^ q) atTop (𝓝 (ρ^q)) := by
  have ha (i) := isClosed_Icc.mem_of_tendsto (hc i)
    (Eventually.of_forall fun j => (u j).profile_mem i)
  let F (L : ℕ) := ∑ i ∈ headSet L, α i ^ q
  have nn (i) := Real.rpow_nonneg (ha i).1 q
  have hm : Monotone F := fun _ _ h => sum_le_sum_of_subset_of_nonneg (head_mono h) fun i _ _ => nn i
  have bd : BddAbove (Set.range F) := by
    refine ⟨3,?_⟩
    rintro _ ⟨L,rfl⟩
    apply (sum_le_sum (s := headSet L) fun i _ => Real.rpow_le_self_of_le_one
      (ha i).1 (ha i).2 hq.le).trans
    apply le_of_tendsto (tendsto_finsetSum (headSet L) (fun i _ => hc i))
    filter_upwards [hp.eventually (eventually_ge_atTop L),
      hp.eventually (eventually_gt_atTop 0)] with j hj hj0
    apply (sum_le_sum_of_subset_of_nonneg (head_mono hj) fun i _ _ =>
      ((u j).profile_mem i).1).trans
    simp only [State.profile, ← sum_div,(u j).total_mass]
    exact (div_le_iff₀ (by exact_mod_cast hj0 : 0 < ((u j).p : ℝ))).mpr le_rfl
  have hn : 0 ≤ ⨆ L, F L := (sum_nonneg (s := headSet 0) fun i _ => nn i).trans (le_ciSup bd 0)
  have hq0 : 0 < q := by linarith
  refine ⟨(⨆ L, F L)^q⁻¹,by positivity,?_,?_⟩
  · intro i
    rw [← Real.rpow_le_rpow_iff (ha i).1 (by positivity) hq0,Real.rpow_inv_rpow hn hq0.ne']
    exact (single_le_sum (s := headSet (i.2+1)) (fun k _ => nn k)
      (by simp [headSet] : i ∈ headSet (i.2+1))).trans (le_ciSup bd _)
  · rw [Real.rpow_inv_rpow hn hq0.ne']
    exact tendsto_atTop_ciSup hm bd

def Admits (valid : State → Prop) (s : State) (q η : ℝ) :=
  ∃ S v, s.Tail S v ∧ valid v ∧ 1 ≤ (2+η)*(s.R q - v.R q) + η*S.card

/-- Type selection and horizontal branching, followed by the limiting one-slot
and ordered-sector comparison. The subsequence is shared by all finite tests.
No premise here bounds W, the size of a paid step, or a secant degree. -/
structure SpectralDeFinettiLimit where
  valid : State → Prop
  select : ∀ {p : ℕ} (D : Fin 3 → ℕ) (f : Form D (Fin p)), Diag univ f → f ≠ 0 →
    ∃ u, valid u ∧ u.p = p ∧ (∀ a, u.n (a,0) ≤ D a) ∧
      ∀ r, Survives u.f r → Survives f r
  branch : ∀ u, valid u → ∀ S : Finset (Fin u.p), S.Nonempty → project S u.f ≠ 0 →
    ∃ v, u.Tail S v ∧ valid v
  limit : ∀ (u : ℕ → State), (∀ j, valid (u j)) → Tendsto (fun j => (u j).p) atTop atTop →
    ∀ α : Letter → ℝ, (∀ i, Tendsto (fun j => (u j).profile i) atTop (𝓝 (α i))) →
    (∃ i, 0 < α i) → ∀ q ρ : ℝ, 1 < q → 0 < ρ →
    Tendsto (fun L => ∑ i ∈ headSet L, α i ^ q) atTop (𝓝 (ρ^q)) →
    ∃ (φ : ℕ → ℕ) (R : Realization α), StrictMono φ ∧
      ∀ L k s t z, R.Witness L k s t z → s.Nonempty → ∀ δ : ℝ, 0 < δ →
        ∀ᶠ j in atTop, ∃ S v, (u (φ j)).Tail S v ∧ valid v ∧
          |(u (φ j)).R q - v.R q - ∑ i ∈ s, weight α ρ q i.val| < δ

namespace SpectralDeFinettiLimit
variable (H : SpectralDeFinettiLimit) {q η : ℝ}

theorem flat_profiles (hq : 1 < q) (hη : 0 < η) (u : ℕ → State) (hv : ∀ i, H.valid (u i))
    (hp : Tendsto (fun j => (u j).p) atTop atTop)
    (hc : ∀ i, Tendsto (fun j => (u j).profile (i,0)) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, Admits H.valid (u j) q η := by
  let a := ⌈1/η⌉₊
  let D (j : ℕ) := ∑ i : Fin 3, (u j).n (i,0)
  have ha : 1 ≤ η*((a : ℝ)+1) := by
    rw [mul_comm,← div_le_iff₀ hη]
    exact (Nat.le_ceil _).trans (by linarith)
  have hl : Tendsto (fun j => (D j : ℝ) / (u j).p) atTop (𝓝 0) := by
    simpa [D,State.profile,sum_div] using tendsto_finsetSum univ (fun i _ => hc i)
  have ht : Tendsto (fun j => (1 : ℝ)/(u j).p + 2*((D j : ℝ)/(u j).p)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp hp)).add (hl.const_mul 2)
  have hh := (ht.const_mul (a : ℝ)).add (hl.const_mul ((a : ℝ)^2))
  simp only [mul_zero,add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one),
    hp.eventually (eventually_gt_atTop 0)] with j hj hj0
  have pp : 0 < ((u j).p : ℝ) := by exact_mod_cast hj0
  have low : a*(1+2*D j)+a^2*D j < (u j).p := by
    field_simp at hj
    rw [show a*(1+2*D j)+a^2*D j = a*(1+2*D j+a*D j) by ring]
    exact_mod_cast hj
  have bd : (u j).bounded (D j) := fun i =>
    single_le_sum (f := fun a => (u j).n (a,0)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  obtain ⟨S,_,hs,hn⟩ := two_bank_bounded 0 (fun i _ => bd i) (bd 0)
    (u j).diag (u j).ne a (by simpa using low)
  obtain ⟨v,hv',vt⟩ := H.branch _ (hv j) S (card_pos.mp (by omega)) hn
  refine ⟨S,v,hv',vt,?_⟩
  rw [hs,Nat.cast_add,Nat.cast_one]
  exact ha.trans (le_add_of_nonneg_left (mul_nonneg (by positivity)
    (sub_nonneg.mpr ((u j).R_mono hv' hq))))

theorem extraction (hq : 1 < q) (hη : 0 < η) :
    ∃ p₀, ∀ s, H.valid s → p₀ ≤ s.p → Admits H.valid s q η := by
  by_contra! h
  choose v hv hp bad using h
  have hcomp := isCompact_univ_pi (fun _ : Letter => isCompact_Icc (a := (0 : ℝ)) (b := 1))
  obtain ⟨α,ha,ψ,hψ,hc⟩ := hcomp.tendsto_subseq
    (x := fun j => (v j).profile) (fun j i _ => (v j).profile_mem i)
  let u := v ∘ ψ
  have hvalid : ∀ j, H.valid (u j) := fun j => hv _
  have top : Tendsto (fun j => (u j).p) atTop atTop := tendsto_atTop_mono
    (fun j => hp (ψ j)) hψ.tendsto_atTop
  have lim : ∀ i, Tendsto (fun j => (u j).profile i) atTop (𝓝 (α i)) :=
    tendsto_pi_nhds.mp hc
  have nonneg (i) := (ha i (Set.mem_univ _)).1
  by_cases pos : ∃ i, 0 < α i
  · obtain ⟨ρ,_,cap,tρ⟩ := limit_radius u top lim hq
    have hr : 0 < ρ := by obtain ⟨i,hi⟩ := pos; exact hi.trans_le (cap i)
    obtain ⟨φ,R,_,transport⟩ := H.limit u hvalid top α lim pos q ρ hq hr tρ
    have hw (i) : 0 ≤ weight α ρ q i := Real.rpow_nonneg (div_nonneg (nonneg i) hr.le) _
    obtain ⟨L,k,s,t,z,cert,hw'⟩ := R.truncation_witness _ hw ρ ρ η cap hr le_rfl hη
      (weighted_profile hq hr nonneg tρ)
    have sn : s.Nonempty := by
      by_contra! he
      rw [he,sum_empty] at hw'
      exact (by positivity : 0 < 1 / (2 + η)).not_ge hw'.le
    obtain ⟨j,S,y,hy,vy,hs⟩ := (transport L k s t z cert sn _ (sub_pos.mpr hw')).exists
    apply bad (ψ (φ j))
    refine ⟨S,y,hy,vy,?_⟩
    have hd := (abs_lt.mp hs).1
    have ht : 1 / (2+η) < (u (φ j)).R q - y.R q := by linarith only [hd]
    rw [div_lt_iff₀ (by positivity)] at ht
    rw [mul_comm (2+η)]
    exact ht.le.trans (le_add_of_nonneg_right (by positivity))
  · push Not at pos
    have hz (i) : α i = 0 := le_antisymm (pos _) (nonneg _)
    obtain ⟨j,hj⟩ := (H.flat_profiles hq hη u hvalid top
      (fun i => by rw [← hz (i,0)]; exact lim _)).exists
    exact bad (ψ j) hj

theorem potential (H : SpectralDeFinettiLimit) : PotentialBound := by
  intro q hq η hη
  obtain ⟨p₀,hp⟩ := H.extraction hq hη
  refine ⟨p₀,fun p d => ?_⟩
  let B := (2+η)*((d : ℝ) ^ (1-1/q) * (3*(p : ℝ)) ^ q⁻¹) + η*p + p₀
  have hb : 0 ≤ B := by unfold B; positivity
  apply le_trans _ (Nat.floor_le hb)
  apply Nat.cast_le.mpr
  apply W_le
  intro D hD f hf hn
  obtain ⟨s,hs,eq,hd,lift⟩ := H.select D f hf hn
  obtain ⟨r,⟨L,hL,hc,ne⟩,le⟩ := s.telescope _ hη hq hp hs
  have cap := s.cap (d := d) (fun i => (hd i).trans (hD i)) hq
  rw [eq] at cap le
  exact lift _ ⟨L,hL,hc.trans (Nat.le_floor (le.trans (by unfold B; gcongr))),ne⟩

end SpectralDeFinettiLimit
end SecantThreshold
