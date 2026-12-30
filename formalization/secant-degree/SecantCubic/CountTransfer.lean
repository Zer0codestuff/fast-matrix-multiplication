import SecantCubic.WordTransfer

/-!
# Count events on a projected block

A count event is the union of all reorderings of a head word within
each color. For a fixed block size the number of reorderings is bounded
independently of the ambient degree. Repeated letters need no division
by stabilizer sizes.
-/
noncomputable section
namespace SecantCubic.Cut
open Finset Equiv Selection SignedModel Filter Topology
open scoped Classical

variable {κ : CubicFormat} {p t h b : ℕ} {u : CubicState κ} {ι : Type}

abbrev Group (κ : CubicFormat) (p t : ℕ) := GroupAt κ (last p t)

def ways (κ : CubicFormat) (b : ℕ) := ∏ c : κ.Color, (b * κ.mult c).factorial

theorem ways_pos (κ : CubicFormat) (b : ℕ) : 0 < ways κ b :=
  prod_pos fun _ _ => Nat.factorial_pos _

theorem ways_card (κ : CubicFormat) (ht : t + b = p) :
    Fintype.card (Group κ p t) = ways κ b := by
  simp only [Group,GroupAt,Fintype.card_pi,Fintype.card_perm,Fintype.card_prod,
    Fintype.card_coe,Fintype.card_fin,last_card (by omega : t ≤ p),ways]
  rw [show p - t = b by omega]

def perm (π : Group κ p t) := labelsOf (blockPerm (last p t) π)

theorem perm_head (π : Group κ p t) (c : κ.Color) (k : Fin (Length p c)) :
    perm π c k ∈ suffixSet (Length p c) (Length t c) ↔
      k ∈ suffixSet (Length p c) (Length t c) := by
  have he (a) (ha : a ∉ suffixSet (Length p c) (Length t c)) : perm π c a = a := by
    obtain ⟨⟨i,j⟩,rfl⟩ := (Selection.slotOrder p c).surjective a
    have hi : i ∉ last p t := by
      simp only [suffixSet,mem_filter,mem_univ,true_and,not_le,slot_prefix] at ha
      simpa using ha
    simp [perm,labelsOf,permCongr_apply,blockPerm,mt (mem_last i).mpr hi]
  by_cases hk : k ∈ suffixSet (Length p c) (Length t c)
  · exact iff_of_true (by
      by_contra hn
      have hx : perm π c k = k := (perm π c).injective (he _ hn)
      exact hn (by rw [hx]; exact hk)) hk
  · rw [he k hk]

def reorder (π : Group κ p t) (R : Assignment κ p h) : Assignment κ p h :=
  fun c k => R c (perm π c k)

theorem reorder_weight (π : Group κ p t) (R : Assignment κ p h) (α : CubicLetter κ → ℝ)
    (ρ q : ℝ) : wordWeight α ρ q t (reorder π R) = wordWeight α ρ q t R := by
  unfold wordWeight
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  let e := (perm π c).subtypeEquiv (fun k => (perm_head π c k).symm)
  exact Fintype.sum_equiv e _ _ fun _ => rfl

def event (μ : Shapes κ p) (t : ℕ) (R : Assignment κ p h) (σ : Labels κ p) :=
  ∀ c, σ c ∈ wordEvent (suffixSet (Length p c) (Length t c)) (rules μ R c)

theorem reorder_event (π : Group κ p t) (R : Assignment κ p h) (μ : Shapes κ p)
    (σ : Labels κ p) :
    event μ t (reorder π R) (σ * perm π) ↔ event μ t R σ := by
  constructor
  · intro he c k hk
    obtain ⟨a,rfl⟩ := (perm π c).surjective k
    exact he c a ((perm_head π c _).mp hk)
  · intro he c k hk
    exact he c _ ((perm_head π c _).mpr hk)

def projectedState (t : ℕ) (A : Realization u h) :=
  A.model.map (cubicProject (last u.p t) u.f)

theorem fixed (A : Realization u h) (π : Group κ u.p t) (σ : Labels κ u.p) :
    projectedState t A (σ * perm π) = projectedState t A σ := by
  have he : act (blockPerm (last u.p t) π) (cubicProject (last u.p t) u.f) =
      cubicProject (last u.p t) u.f :=
    funext (cubicProject_sym _ _ _ (by intro c i j hi; simp [blockPerm,mt (mem_last i).mpr hi]))
  unfold projectedState perm
  rw [← Model.move,he]

def piece (A : Realization u h) (R : Assignment κ u.p h) (t : ℕ) (σ : Labels κ u.p) :=
  if event u.diagram t R σ then projectedState t A σ else 0

theorem shifted_pair (A : Realization u h) (R : Assignment κ u.p h) (π : Group κ u.p t) :
    inner (fun σ => A.state (σ * perm π)) (piece A R t) =
      inner (test t (rules u.diagram (reorder π R)) A.state) (projectedState t A) := by
  refine Fintype.sum_equiv (Equiv.mulRight (perm π)) _ _ fun σ => ?_
  refine sum_congr rfl fun i _ => ?_
  have he : test t (rules u.diagram (reorder π R)) A.state (σ * perm π) =
      if event u.diagram t (reorder π R) (σ * perm π) then A.state (σ * perm π) else 0 := by
    unfold test event
    split_ifs <;> rfl
  simp only [Equiv.coe_mulRight,he,fixed,piece,reorder_event]
  split <;> simp

theorem average_pair [Fintype ι] {G : Type} [Fintype G]
    (x : G → Space κ p ι) (y : Space κ p ι) :
    inner ((Fintype.card G : ℂ)⁻¹ • ∑ π, x π) y =
      (Fintype.card G : ℂ)⁻¹ * ∑ π, inner (x π) y := by
  simp only [inner,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,Complex.star_def,
    map_mul,map_sum,map_inv₀,map_natCast,mul_assoc,Finset.sum_mul,← Finset.mul_sum]
  congr 1
  rw [sum_comm (s := (univ : Finset G))]
  exact sum_congr rfl fun _ _ => sum_comm

theorem projected_pair (t : ℕ) (A : Realization u h) (R : Assignment κ u.p h) :
    ((massSq (piece A R t) : ℝ) : ℂ) =
      (Fintype.card (Group κ u.p t) : ℂ)⁻¹ *
        ∑ π : Group κ u.p t,
          inner (test t (rules u.diagram (reorder π R)) A.state) (projectedState t A) := by
  let G := Group κ u.p t
  have he : cubicProject (last u.p t) u.f =
      (Fintype.card G : ℂ)⁻¹ • ∑ π : G, act (blockPerm (last u.p t) π) u.f := by
    funext w; simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul]; rfl
  have hpair : ((massSq (piece A R t) : ℝ) : ℂ) =
      inner (projectedState t A) (piece A R t) := by
    simp only [massSq,inner,Complex.ofReal_sum,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,
      Complex.star_def]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun i _ => ?_
    unfold piece; split <;> simp
  have ha : projectedState t A = (Fintype.card G : ℂ)⁻¹ •
      ∑ π : G, (fun σ => A.state (σ * perm π)) := by
    unfold projectedState
    rw [he,map_smul,map_sum]
    refine congrArg (fun y : Space κ u.p (Spectators u.diagram h) => (Fintype.card G : ℂ)⁻¹ • y) ?_
    exact sum_congr rfl fun π _ => funext (A.model.move (blockPerm _ π) u.f)
  rw [hpair]
  conv_lhs => rw [ha,average_pair]
  exact congrArg (fun z => (Fintype.card G : ℂ)⁻¹ * z)
    (sum_congr rfl fun π _ => shifted_pair A R π)


def countPiece (t : ℕ) (A : Realization u h) (R : Assignment κ u.p h) :=
  fun σ => if ∃ π : Group κ u.p t, event u.diagram t (reorder π R) σ then
    projectedState t A σ else 0

theorem count_bound (t : ℕ) (A : Realization u h) (R : Assignment κ u.p h) :
    massSq (countPiece t A R) ≤ ∑ π : Group κ u.p t, massSq (piece A (reorder π R) t) := by
  unfold massSq
  rw [sum_comm (s := (univ : Finset (Group κ u.p t)))]
  refine sum_le_sum fun σ _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  unfold countPiece
  split
  · next he =>
    obtain ⟨π,hπ⟩ := he
    refine le_trans ?_ (single_le_sum (f := fun τ => ‖piece A (reorder τ R) t σ i‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ π))
    simp [piece,hπ]
  · simpa using (sum_nonneg (s := (univ : Finset (Group κ u.p t)))
      fun π _ => sq_nonneg ‖piece A (reorder π R) t σ i‖)

theorem one_large {G : Type} [Fintype G] [Nonempty G] (a : G → ℝ) {s : ℝ}
    (he : (Fintype.card G : ℝ) * s ≤ ∑ g, a g) : ∃ g, s ≤ a g := by
  by_contra! h
  have hh := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun g _ => h g)
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  exact he.not_gt hh

theorem choose_order (t : ℕ) (A : Realization u h) (R : Assignment κ u.p h) :
    ∃ π : Group κ u.p t, massSq (piece A R t) ≤ overlap t A (reorder π R) := by
  let G := Group κ u.p t
  apply one_large (fun π : G => overlap t A (reorder π R))
  have he := congrArg norm (projected_pair t A R)
  have hn : 0 ≤ massSq (piece A R t) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,norm_mul,norm_inv,
    Complex.norm_natCast] at he
  rw [he,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := G)),one_mul]
  exact norm_sum_le _ _

theorem count_overlap (ht : t + b = u.p) (A : Realization u h) (R : Assignment κ u.p h)
    (α : CubicLetter κ → ℝ) (ρ q : ℝ) {η : ℝ} (ho : η ≤ massSq (countPiece t A R)) :
    ∃ R', wordWeight α ρ q t R' = wordWeight α ρ q t R ∧
      η / ways κ b ≤ overlap t A R' := by
  have hn : 0 < (ways κ b : ℝ) := by exact_mod_cast ways_pos κ b
  obtain ⟨π,hπ⟩ := one_large (fun π : Group κ u.p t => massSq (piece A (reorder π R) t))
    (s := η / ways κ b) (by
      rw [ways_card κ ht,mul_div_cancel₀ _ hn.ne']
      exact ho.trans (count_bound t A R))
  obtain ⟨τ,hτ⟩ := choose_order t A (reorder π R)
  exact ⟨reorder τ (reorder π R),by rw [reorder_weight,reorder_weight],hπ.trans hτ⟩

/-- Transfer of a uniformly positive projected count event. The block size,
its counts and its order may be chosen after seeing the realization, with
the size fixed along the sequence. -/
theorem count_transfer {u : ℕ → CubicState κ} (hu : ∀ j, (u j).Selected)
    (hp : Tendsto (fun j => (u j).p) atTop atTop)
    {α : CubicLetter κ → ℝ}
    (hc : ∀ i, Tendsto (fun j => (u j).profile i) atTop (𝓝 (α i)))
    {h : ℕ → ℕ} (hh : Tendsto h atTop atTop)
    (hr : Tendsto (fun j => (h j : ℝ) / (u j).p) atTop (𝓝 0))
    {ρ q η δ : ℝ} (hρ : 0 < ρ) (hq : 1 < q) (hb : 0 < b) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ t, t + b = (u j).p →
      ∀ (A : Realization (u j) (h j)) (R : Assignment κ (u j).p (h j)),
      η ≤ massSq (countPiece t A R) →
      ∃ v, (u j).Tail (last (u j).p t) v ∧ v.Selected ∧
        |(∑ i ∈ Strip.changes (u j) v, cubicWeight α ρ q i) - wordWeight α ρ q t R| < δ := by
  have hw := word_transfer hu hp hc hh hr ρ hq hb
    (div_pos hη (Nat.cast_pos.mpr (ways_pos κ b))) (half_pos hδ)
  filter_upwards [hw,Strip.uniform_spectral hp hc hq hρ b (half_pos hδ)]
    with j hj hd t ht A R ho
  obtain ⟨R',he,hr'⟩ := count_overlap ht A R α ρ q ho
  obtain ⟨v,hv,hs,hc'⟩ := hj t ht A R' hr'
  have hcost := hd _ _ hv (by rw [last_card (by omega : t ≤ (u j).p)]; omega)
  rw [he] at hc'
  refine ⟨v,hv,hs,?_⟩
  rw [abs_sub_comm] at hcost
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hcost hc').trans_eq (add_halves δ))

end SecantCubic.Cut
