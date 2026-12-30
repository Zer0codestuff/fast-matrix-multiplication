import SecantCubic.RowCounts

/-!
# Detecting a product of selected columns on a finite head
-/
noncomputable section
namespace SecantCubic.Cut.Slot
open Matrix Finset Sum Filter Topology MeasureTheory QuantumDeFinetti QuantumDeFinetti.Source
open scoped Classical ComplexOrder MatrixOrder

variable {κ : CubicFormat} {b L : ℕ} {I : Type} [Fintype I]

def gram (P : Fin b → Matrix I I ℂ) (s : Finset (Fin b)) : Matrix I I ℂ :=
  fun i j => ∏ t ∈ s, P t i j

theorem gram_pos {P : Fin b → Matrix I I ℂ} (hp : ∀ t, (P t).PosSemidef)
    (s : Finset (Fin b)) : (gram P s).PosSemidef := by
  induction s using Finset.induction_on with
  | empty =>
    simpa [show gram P ∅ = rankOneMat (fun _ : I => 1) by ext; simp [gram,rankOneMat]]
      using rankOneMat_posSemidef (fun _ : I => 1)
  | @insert t s h ih =>
    have he : gram P (insert t s) = (P t) ⊙ (gram P s) := by
      ext; simp [gram,prod_insert h]
    rw [he]
    exact (hp t).hadamard ih

theorem gram_le {P Q : Fin b → Matrix I I ℂ} (hp : ∀ t, (P t).PosSemidef)
    (hle : ∀ t, P t ≤ Q t) (s : Finset (Fin b)) : gram P s ≤ gram Q s := by
  induction s using Finset.induction_on with
  | empty =>
    exact le_of_eq (by ext; simp [gram])
  | @insert t s h ih =>
    rw [Matrix.le_iff]
    have he : gram Q (insert t s) - gram P (insert t s) =
        (Q t - P t) ⊙ gram P s + Q t ⊙ (gram Q s - gram P s) := by
      ext
      simp [gram,prod_insert h]
      ring
    rw [he]
    exact ((Matrix.le_iff.mp (hle t)).hadamard (gram_pos hp s)).add
      (((hp t).nonneg.trans (hle t)).posSemidef.hadamard (Matrix.le_iff.mp ih))

theorem column_le (B : Matrix I I ℂ) (a : I) :
    rankOneMat (fun i => B i a) ≤ B * Bᴴ := by
  have he : B * Bᴴ = ∑ j, rankOneMat (fun i => B i j) := by
    ext
    simp [Matrix.mul_apply,Matrix.sum_apply,rankOneMat]
  rw [he]
  exact single_le_sum (fun i _ => (rankOneMat_posSemidef (fun k => B k i)).nonneg) (mem_univ a)

structure HeadTest (κ : CubicFormat) (b : ℕ) where
  I : Type
  [finite : Fintype I]
  level : ℕ
  w : I → Fin b → ↥(alphabet κ level)
  c : I → ℂ

attribute [instance] HeadTest.finite

namespace HeadTest
variable (T : HeadTest κ b)

def terms (p : T.I × T.I) : Nested.Term (alphabet κ) :=
  ⟨T.level,b,T.w p.1,T.w p.2,star (T.c p.1) * T.c p.2⟩

def site (x : Point κ) (t : Fin b) : Matrix T.I T.I ℂ :=
  fun i j => x.val ((T.w i t).val,(T.w j t).val)

theorem site_pos (x : Point κ) (t : Fin b) : (T.site x t).PosSemidef :=
  Kernel.psd x (fun i => (T.w i t).val)

theorem score (x : Point κ) :
    ∑ p, (T.terms p).value x = (star T.c ⬝ᵥ (gram (T.site x) univ *ᵥ T.c)).re := by
  rw [Fintype.sum_prod_type]
  simp only [Nested.Term.value,terms,dotProduct,mulVec,Complex.re_sum,Finset.mul_sum,
    Pi.star_apply,gram,site]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [mul_assoc,mul_comm (T.c j)]
    rfl

def Selects (v : Symbol κ → ℂ) (B : Matrix (Index κ L) (Index κ L) ℂ)
    (u : Fin b → T.I → ℂ) : Prop :=
  ∀ t, (∀ i, pairs (T.w i t).val ∧ u t i = v (T.w i t).val) ∨
    ∃ (a : Index κ L) (f : T.I → Index κ L), ∀ i,
      (T.w i t).val = inl (f i).val ∧ u t i = B (f i) a

theorem select_le {x : Point κ} {v : Symbol κ → ℂ} (h : Pure x v)
    {B : Matrix (Index κ L) (Index κ L) ℂ}
    (he : B * Bᴴ = (single x).submatrix Subtype.val Subtype.val)
    {u : Fin b → T.I → ℂ} (hs : T.Selects v B u) (t : Fin b) :
    rankOneMat (u t) ≤ T.site x t := by
  rcases hs t with hp|⟨a,f,hf⟩
  · apply le_of_eq
    ext i j
    rw [rankOneMat,site,h _ _ (hp i).1 (hp j).1,(hp i).2,(hp j).2]
    rfl
  · have hle := column_le B a
    rw [he,Matrix.le_iff] at hle
    rw [Matrix.le_iff]
    convert hle.submatrix f using 1
    ext i j
    simp [rankOneMat,site,single,(hf i).1,(hf j).1,(hf i).2,(hf j).2]

theorem score_pos {x : Point κ} {v : Symbol κ → ℂ} (h : Pure x v)
    {B : Matrix (Index κ L) (Index κ L) ℂ}
    (he : B * Bᴴ = (single x).submatrix Subtype.val Subtype.val)
    {u : Fin b → T.I → ℂ} (hs : T.Selects v B u)
    (hn : ∑ i, star (T.c i) * ∏ t, u t i ≠ 0) :
    0 < ∑ p, (T.terms p).value x := by
  let z (i : T.I) := ∏ t, u t i
  have hl := gram_le (P := fun t => rankOneMat (u t))
    (fun t => rankOneMat_posSemidef _) (T.select_le h he hs) univ
  have hg : gram (fun t => rankOneMat (u t)) univ = rankOneMat z := by
    ext; simp [gram,rankOneMat,z,prod_mul_distrib]
  rw [hg,Matrix.le_iff] at hl
  have hb := (Complex.nonneg_iff.mp (hl.dotProduct_mulVec_nonneg T.c)).1
  rw [sub_mulVec,dotProduct_sub,Complex.sub_re,rankOneMat_dotProduct] at hb
  have hc : ∑ i, star (z i) * T.c i ≠ 0 := by
    intro he
    apply hn
    simpa [star_sum,star_mul,z] using congrArg star he
  rw [T.score]
  refine lt_of_lt_of_le ?_ (sub_nonneg.mp hb)
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_pos.mpr hc

end HeadTest
open SignedModel Selection SecantThreshold

variable {u : ℕ → CubicState κ} {h : ℕ → ℕ} {α : CubicLetter κ → ℝ}

abbrev Slots (u : ℕ → CubicState κ) := ∀ j, Source (Symbol κ) (u j).p

def HeadTest.observation (T : HeadTest κ b) (D : Slots u) (j : ℕ) : ℝ :=
  ∑ p, (nested D (alphabet_mono κ)).observed (T.terms p) j

/-- The finite estimate allows a vanishing error and a constant depending on
the chosen coefficient, but neither depends on any mixture or support point. -/
def Controls (D : Slots u) (A : ∀ j, Realization (u j) (h j)) (α : CubicLetter κ → ℝ)
    (s : Finset (Index κ L)) (T : HeadTest κ b) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    ∃ (t : ℕ) (W : Assignment κ (u j).p (h j)), t + b = (u j).p ∧
      c * T.observation D j ≤ massSq (countPiece t (A j) W) + ε ∧
      ∀ ρ q : ℝ, wordWeight α ρ q t W = ∑ i ∈ s, cubicWeight α ρ q i.val

/-- The algebraic coefficient and the finite projection estimate must refer
to the same head test. No lower bound on its observed mass is assumed. -/
def Projection (D : Slots u) (A : ∀ j, Realization (u j) (h j)) (α : CubicLetter κ → ℝ) :
    Prop :=
  ∀ (v : Symbol κ → ℂ) (L k : ℕ) (s r : Finset (Index κ L)) (z : Index κ L → ℂ)
    (B : Matrix (Index κ L) (Index κ L) ℂ),
    (∀ i j : Index κ L, i.val.1 ≠ j.val.1 → B i j = 0) →
    0 < k + r.card → 2 * k + r.card = s.card →
    mixedSquare (pencil (fun e : Index κ L =>
      (slice v e.val).submatrix Subtype.val Subtype.val) z) B s r ≠ 0 →
    ∃ (T : HeadTest κ (k + r.card)) (f : Fin (k + r.card) → T.I → ℂ),
      T.Selects v B f ∧ (∑ i, star (T.c i) * ∏ t, f t i) ≠ 0 ∧ Controls D A α s T

theorem Projection.visible {D : Slots u} {A : ∀ j, Realization (u j) (h j)}
    (H : Projection D A α) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {μ : Measure (Point κ)} [IsProbabilityMeasure μ]
    (hr : (nested D (alphabet_mono κ)).Represents φ μ) {x : Point κ} (hx : x ∈ topSupport μ)
    {v : Symbol κ → ℂ} (hv : Pure x v) (R : Moments α) (hX : R.X = slice v)
    (hB : R.B = single x) :
    Visible (u := u ∘ φ) (h := h ∘ φ) (fun j => A (φ j)) R := by
  intro L k s r z hk hs hd
  unfold Moments.slices at hd
  rw [hX] at hd
  obtain ⟨T,f,hf,hn,c,hc,hbound⟩ := H v L k s r z (R.root L) (R.root_bank L) hk hs hd
  have he := R.factor L
  rw [Moments.cornerB,hB] at he
  have hp := T.score_pos hv he hf hn
  have hnn (y : Point κ) : 0 ≤ ∑ p, (T.terms p).value y := by
    rw [T.score]
    exact (Complex.nonneg_iff.mp ((gram_pos (T.site_pos y) univ).dotProduct_mulVec_nonneg _)).1
  obtain ⟨η,hη,hobs⟩ := hr.detect T.terms hnn hx hp
  have hpos := half_pos (mul_pos hc hη)
  refine ⟨_,hpos,?_⟩
  filter_upwards [hobs,hφ.tendsto_atTop.eventually (hbound _ hpos)] with j hj hb
  obtain ⟨t,W,ht,hw,heq⟩ := hb
  refine ⟨t,W,ht,?_,heq⟩
  change η < T.observation D (φ j) at hj
  change c * η / 2 ≤ massSq (countPiece t (A (φ j)) W)
  linarith [mul_lt_mul_of_pos_left hj hc]

def FixedBudget (u : ℕ → CubicState κ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ ∀ j (S : Finset (Fin (u j).p)),
    S.card = a + 1 → cubicProject S (u j).f = 0

def FiniteEstimates (κ : CubicFormat) : Prop :=
  ∀ (u : ℕ → CubicState κ), (∀ j, (u j).Selected) →
    Tendsto (fun j => (u j).p) atTop atTop →
    ∀ α : CubicLetter κ → ℝ, (∀ i, Tendsto (fun j => (u j).profile i) atTop (𝓝 (α i))) →
    (∃ i, 0 < α i) →
    ∃ (h : ℕ → ℕ) (A : ∀ j, Realization (u j) (h j)) (D : Slots u),
      Tendsto h atTop atTop ∧ Tendsto (fun j => (h j : ℝ) / (u j).p) atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, Sectors (D j)) ∧ (∀ i, CountLaw D i (fun j => (u j).profile i)) ∧
      (∀ i k : CubicLetter κ, i.1 = k.1 → i ≠ k → Probe.Small (rowTest α i k) D) ∧
      Projection D A α ∧ (FixedBudget u → Tight D)

theorem FiniteEstimates.localLimit (H : FiniteEstimates κ) : LocalLimit κ := by
  intro u hu hp α hα ha
  obtain ⟨h,A,D,hh,hr,hsec,hcount,hrows,hproj,hm⟩ := H u hu hp α hα ha
  obtain ⟨φ,μ,x,v,R,hφ,hμ,hx,hs,_,hv,hX,hB,hf⟩ :=
    (finite_tests hsec hp (p := fun j => (u j).profile) hα hcount hrows).extract hp
  exact ⟨φ,h ∘ φ,fun j => A (φ j),R,hφ,hh.comp hφ.tendsto_atTop,hr.comp hφ.tendsto_atTop,
    hproj.visible hφ hs hx hv R hX hB,fun hb => hf ((hm hb).mass hp)⟩

end SecantCubic.Cut.Slot
