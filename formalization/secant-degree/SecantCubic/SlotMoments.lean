import SecantCubic.CoefficientTests
import SecantCubic.MomentPencil

/-!
# Cubic marginal tests on oriented pairs and singles

Pairs use a single coordinate for the two orientations. The contraction
visits each orientation, so the useful-mass test divides its sum by two.
-/
noncomputable section
namespace SecantCubic.Cut.Slot
open Matrix Finset Sum Filter Topology MeasureTheory QuantumDeFinetti QuantumDeFinetti.Source
open scoped Classical ComplexOrder

variable {κ : CubicFormat}

abbrev Triple (κ : CubicFormat) := CubicLetter κ × CubicLetter κ × CubicLetter κ
abbrev Symbol (κ : CubicFormat) := CubicLetter κ ⊕ Triple κ
abbrev Point (κ : CubicFormat) := SubStateSpace (Symbol κ)

def pairs (s : Symbol κ) : Prop := s.isRight = true

def code : CubicLetter κ → ℕ := Encodable.encode

def addr (e i k : CubicLetter κ) : Symbol κ :=
  if code i < code k then inr (e,i,k) else inr (e,k,i)

def orient (e i k : CubicLetter κ) : ℂ :=
  if ColorTriple κ e.1 i.1 k.1 then
    if code i < code k then 1 else if code k < code i then -1 else 0
  else 0

def slice (v : Symbol κ → ℂ) (e : CubicLetter κ) :
    Matrix (CubicLetter κ) (CubicLetter κ) ℂ := fun i k => orient e i k * v (addr e i k)

theorem skew (v : Symbol κ → ℂ) (e : CubicLetter κ) : (slice v e)ᵀ = -slice v e := by
  ext i k
  have hh : ColorTriple κ e.1 k.1 i.1 ↔ ColorTriple κ e.1 i.1 k.1 := by
    unfold ColorTriple
    simp only [add_comm (if _ = k.1 then (1 : ℕ) else 0) (if _ = i.1 then 1 else 0)]
  simp only [Matrix.transpose_apply,Matrix.neg_apply,slice,orient,addr,hh]
  by_cases hc : ColorTriple κ e.1 i.1 k.1
  swap
  · simp [hc]
  simp only [ite_eq_left hc]
  rcases lt_trichotomy (code i) (code k) with h|h|h
  · simp [h,h.not_gt]
  · simp [h]
  · simp [h,h.not_gt]

theorem colors (v : Symbol κ → ℂ) (e i k : CubicLetter κ) (h : slice v e i k ≠ 0) :
    ColorTriple κ e.1 i.1 k.1 := by
  by_contra hn
  simp [slice,orient,hn] at h

def single (x : Point κ) : Matrix (CubicLetter κ) (CubicLetter κ) ℂ :=
  fun i j => x.val (inl i,inl j)

def Pure (x : Point κ) (v : Symbol κ → ℂ) :=
  ∀ a b, pairs a → pairs b → x.val (a,b) = v a * star (v b)

theorem pair_addr (e i k : CubicLetter κ) : pairs (addr e i k) := by
  unfold addr
  split <;> rfl

def rowTest (α : CubicLetter κ → ℝ) (i j : CubicLetter κ) (L : ℕ) :
    Probe (Symbol κ) (Option (Option (Index κ L × Index κ L))) where
  coord
    | none => none
    | some none => some (inl i,inl j)
    | some (some (e,k)) => some (addr e i k,addr e j k)
  weight
    | none => -(if i = j then (α i : ℂ) else 0)
    | some none => 1
    | some (some (e,k)) => orient e i k * star (orient e j k)

def massTest (κ : CubicFormat) (L : ℕ) :
    Probe (Symbol κ) (Option (Index κ L ⊕ (Index κ L × Index κ L × Index κ L))) where
  coord
    | none => none
    | some (inl i) => some (inl i.val,inl i.val)
    | some (inr (e,i,k)) => some (addr e.val i.val k.val,addr e.val i.val k.val)
  weight
    | none => -1
    | some (inl _) => 1
    | some (inr (e,i,k)) => orient e.val i.val k.val * star (orient e.val i.val k.val) / 2

theorem contract {x : Point κ} {v : Symbol κ → ℂ} (h : Pure x v) (e i j k : CubicLetter κ) :
    orient e i k * star (orient e j k) * x.val (addr e i k,addr e j k) =
      slice v e i k * star (slice v e j k) := by
  rw [h _ _ (pair_addr ..) (pair_addr ..)]
  simp only [slice,star_mul]
  ring

theorem row_eq {x : Point κ} {v : Symbol κ → ℂ} (h : Pure x v)
    (α : CubicLetter κ → ℝ) (i j : CubicLetter κ) (L : ℕ) :
    (rowTest α i j L).value x =
      (∑ e ∈ cubicHeadSet κ L, ∑ k ∈ cubicHeadSet κ L, slice v e i k * star (slice v e j k)) +
        single x i j - (if i = j then (α i : ℂ) else 0) := by
  simp only [Probe.value,Fintype.sum_option,Fintype.sum_prod_type,rowTest,eval,mul_one,one_mul,
    contract h,single]
  simp_rw [← Finset.sum_attach (cubicHeadSet κ L)]
  rw [sub_eq_add_neg,add_comm _ (-_),add_comm (x.val _)]
  rfl

theorem mass_eq {x : Point κ} {v : Symbol κ → ℂ} (h : Pure x v) (L : ℕ) :
    (massTest κ L).value x =
      (∑ e : Index κ L, ∑ i : Index κ L, ∑ k : Index κ L,
        slice v e i k * star (slice v e i k)) / 2 +
        (∑ i : Index κ L, single x i i) - 1 := by
  simp only [Probe.value,Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_prod_type,
    massTest,eval,mul_one,one_mul,div_mul_eq_mul_div,contract h,single,← Finset.sum_div]
  ring

theorem diagonal_sum (x : Point κ) : Summable (fun i => (x.val (i,i)).re) :=
  summable_of_sum_le (fun i => (Complex.nonneg_iff.mp (Kernel.diag x i)).1) x.property.2

theorem squares {x : Point κ} {v : Symbol κ → ℂ} (h : Pure x v) :
    Summable (fun t : Triple κ => ‖slice v t.1 t.2.1 t.2.2‖ ^ 2) := by
  let rev : Triple κ → Symbol κ := fun t => inr (t.1,t.2.2,t.2.1)
  have hr : Function.Injective rev := by
    rintro ⟨e,i,k⟩ ⟨e',i',k'⟩
    simp [rev,and_comm]
  have hi : Function.Injective (inr : Triple κ → Symbol κ) := inr_injective
  refine ((diagonal_sum x |>.comp_injective hi).add
    ((diagonal_sum x).comp_injective hr)).of_nonneg_of_le (fun t => sq_nonneg _) ?_
  rintro ⟨e,i,k⟩
  have hd (a : Triple κ) : (x.val (inr a,inr a)).re = ‖v (inr a)‖ ^ 2 := by
    rw [h (inr a) (inr a) rfl rfl,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  simp only [Function.comp_apply,rev,hd,slice,orient,addr]
  split_ifs <;> simp <;> positivity

theorem cross {x : Point κ} {v : Symbol κ → ℂ} (h : Pure x v) (i j : CubicLetter κ) :
    Summable (fun t : CubicLetter κ × CubicLetter κ =>
      slice v t.1 i t.2 * star (slice v t.1 j t.2)) := by
  have hs (a : CubicLetter κ) : Summable (fun t : CubicLetter κ × CubicLetter κ =>
      ‖slice v t.1 a t.2‖ ^ 2) :=
    (squares h).comp_injective (i := fun t : CubicLetter κ × CubicLetter κ => (t.1,a,t.2))
      (by rintro ⟨_,_⟩ ⟨_,_⟩; simp)
  refine ((hs i).add (hs j)).of_norm_bounded fun t => ?_
  rw [norm_mul,norm_star]
  nlinarith [sq_nonneg (‖slice v t.1 i t.2‖ - ‖slice v t.1 j t.2‖)]

theorem heads (κ : CubicFormat) : Tendsto (cubicHeadSet κ) atTop atTop :=
  tendsto_atTop_finset_of_monotone (fun _ _ h => cubicHead_mono h)
    (fun a => ⟨a.2 + 1,by simp [cubicHeadSet]⟩)

theorem boxes {β γ : Type} {s : ℕ → Finset β} {t : ℕ → Finset γ}
    (hs : Monotone s) (ht : Monotone t)
    (hs' : Tendsto s atTop atTop) (ht' : Tendsto t atTop atTop) :
    Tendsto (fun L => s L ×ˢ t L) atTop atTop := by
  apply tendsto_atTop_finset_of_monotone (fun _ _ h => product_subset_product (hs h) (ht h))
  rintro ⟨i,j⟩
  obtain ⟨L,hi,hj⟩ := ((hs'.eventually (eventually_ge_atTop {i})).and
    (ht'.eventually (eventually_ge_atTop {j}))).exists
  exact ⟨L,mem_product.mpr ⟨hi (mem_singleton_self _),hj (mem_singleton_self _)⟩⟩

theorem row_converges {x : Point κ} {v : Symbol κ → ℂ} (h : Pure x v)
    (i j : CubicLetter κ) :
    ∃ a : ℂ, Tendsto (fun L => (∑ e ∈ cubicHeadSet κ L, ∑ k ∈ cubicHeadSet κ L,
      slice v e i k * star (slice v e j k)) + single x i j) atTop (𝓝 a) := by
  have hm : Monotone (cubicHeadSet κ) := fun _ _ h => cubicHead_mono h
  have ht := (cross h i j).hasSum.comp (boxes hm hm (heads κ) (heads κ))
  refine ⟨_, (ht.add_const (single x i j)).congr fun L => ?_⟩
  simp [sum_product]

theorem mass_converges {x : Point κ} {v : Symbol κ → ℂ} (h : Pure x v) :
    ∃ a : ℂ, Tendsto (fun L => (massTest κ L).value x) atTop (𝓝 a) := by
  have hm : Monotone (cubicHeadSet κ) := fun _ _ h => cubicHead_mono h
  have ht := (squares h).hasSum.comp (boxes hm (fun _ _ h => product_subset_product (hm h) (hm h))
    (heads κ) (boxes hm hm (heads κ) (heads κ)))
  have hi := ((diagonal_sum x).comp_injective
    (show Function.Injective (inl : CubicLetter κ → Symbol κ) from inl_injective)).hasSum.comp (heads κ)
  refine ⟨_, (((ht.ofReal.div_const 2).add hi.ofReal).sub_const 1).congr fun L => ?_⟩
  have hd (i : CubicLetter κ) : ((x.val (inl i,inl i)).re : ℂ) = single x i i :=
    Complex.ext rfl (Complex.nonneg_iff.mp (Kernel.diag x (inl i))).2
  rw [mass_eq h]
  simp only [Function.comp_apply,sum_product,Complex.ofReal_sum,hd,Complex.star_def,
    Complex.mul_conj,Complex.sq_norm]
  simp_rw [← Finset.sum_attach (cubicHeadSet κ L)]
  rfl

def moments {α : CubicLetter κ → ℝ} {x : Point κ} {v : Symbol κ → ℂ}
    (h : Pure x v) (hb : ∀ i j : CubicLetter κ, i.1 ≠ j.1 → single x i j = 0)
    (hf : ∀ i j, ∀ a : ℂ, Tendsto (fun L => (rowTest α i j L).value x) atTop (𝓝 a) → a = 0) :
    Moments α where
  X := slice v
  B := single x
  skew := skew v
  colors := colors v
  positive L := Kernel.psd x (fun i : Index κ L => inl i.val)
  bank := hb
  marginal := by
    intro i j
    obtain ⟨a,ha⟩ := row_converges h i j
    have he := hf i j _ ((ha.sub_const (if i = j then (α i : ℂ) else 0)).congr
      (fun L => (row_eq h α i j L).symm))
    rwa [← sub_eq_zero.mp he]

theorem useful_eq {α : CubicLetter κ → ℝ} {x : Point κ} {v : Symbol κ → ℂ}
    (h : Pure x v) (R : Moments α) (hX : R.X = slice v) (hB : R.B = single x) (L : ℕ) :
    ((massTest κ L).value x).re = R.useful L - 1 := by
  rw [mass_eq h,Moments.useful]
  have he : (SecantThreshold.density (R.slices L)).trace =
      ∑ e : Index κ L, ∑ i : Index κ L, ∑ k : Index κ L,
        slice v e i k * star (slice v e i k) := by
    rw [SecantThreshold.density,Matrix.trace_sum]
    simp only [Matrix.trace,Matrix.diag,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Moments.slices,Matrix.submatrix_apply,hX]
  rw [← he]
  simp [Moments.cornerB,Matrix.trace,Matrix.diag,hB]

theorem full_mass {α : CubicLetter κ → ℝ} {x : Point κ} {v : Symbol κ → ℂ}
    (h : Pure x v) (R : Moments α) (hX : R.X = slice v) (hB : R.B = single x)
    (hf : ∀ a : ℂ, Tendsto (fun L => (massTest κ L).value x) atTop (𝓝 a) → a = 0) :
    Tendsto R.useful atTop (𝓝 1) := by
  obtain ⟨a,ha⟩ := mass_converges h
  rw [hf a ha] at ha
  have he := (Complex.continuous_re.tendsto _).comp ha
  simpa only [Function.comp_def,useful_eq h R hX hB,Complex.zero_re,sub_add_cancel,zero_add]
    using he.add_const 1

def alphabet (κ : CubicFormat) (n : ℕ) : Finset (Symbol κ) :=
  (range n).preimage Encodable.encode Encodable.encode_injective.injOn

theorem alphabet_mono (κ : CubicFormat) : Monotone (alphabet κ) := by
  intro n m h s hs
  simp only [alphabet,mem_preimage,mem_range] at hs ⊢
  exact lt_of_lt_of_le hs h

variable {M : ℕ → ℕ} {D : ∀ j, Source (Symbol κ) (M j)} {α : CubicLetter κ → ℝ}

structure Tests (D : ∀ j, Source (Symbol κ) (M j)) (α : CubicLetter κ → ℝ) : Prop where
  swap : ∀ a b, pairs a → pairs b → Tendsto (fun j =>
    sample D j ![a,b] ![a,b] - sample D j ![a,b] ![b,a]) atTop (𝓝 0)
  banks : ∀ i j : CubicLetter κ, i.1 ≠ j.1 →
    Tendsto (fun n => sample D n ![inl i,inl j] ![inl j,inl i]) atTop (𝓝 0)
  rows : ∀ i j, Probe.Small (rowTest α i j) D

/-- A single support point works for all rows, all cutoff levels and all
finite experiments, including those specified after the point is chosen. -/
theorem Tests.extract (H : Tests D α) (hp : Tendsto M atTop atTop) :
    ∃ (φ : ℕ → ℕ) (μ : Measure (Point κ)) (x : Point κ) (v : Symbol κ → ℂ) (R : Moments α),
      StrictMono φ ∧ IsProbabilityMeasure μ ∧ x ∈ topSupport μ ∧
      (nested D (alphabet_mono κ)).Represents φ μ ∧ Law D φ μ ∧
      Pure x v ∧ R.X = slice v ∧ R.B = single x ∧
      (Probe.Small (massTest κ) D → Tendsto R.useful atTop (𝓝 1)) := by
  obtain ⟨φ,μ,hφ,hμ,hr,hl⟩ := raw_limits D (alphabet_mono κ)
    (fun a => by simpa [alphabet] using eventually_gt_atTop (Encodable.encode a)) hp
  have law : Law D φ μ := hl
  have ha : ∀ᵐ x ∂μ, ∀ i j, ∀ a : ℂ, Tendsto (fun L => (rowTest α i j L).value x)
      atTop (𝓝 a) → a = 0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => Probe.force law hφ (H.rows i j)
  have hm : ∀ᵐ x ∂μ, Probe.Small (massTest κ) D →
      ∀ a : ℂ, Tendsto (fun L => (massTest κ L).value x) atTop (𝓝 a) → a = 0 := by
    by_cases h : Probe.Small (massTest κ) D
    · exact (Probe.force law hφ h).mono fun _ hx _ => hx
    · exact ae_of_all μ fun _ he => (h he).elim
  obtain ⟨x,⟨hx,hf⟩,hs⟩ := ((ha.and hm).and (ae_mem_topSupport μ)).exists
  obtain ⟨v,hv⟩ := law.pure pairs (fun a b h k => (H.swap a b h k).comp hφ.tendsto_atTop) hs
  have hb (i j : CubicLetter κ) (h : i.1 ≠ j.1) : single x i j = 0 :=
    law.separate (a := inl i) (b := inl j) ((H.banks i j h).comp hφ.tendsto_atTop) hs
  let R := moments (v := v) (x := x) hv hb hx
  exact ⟨φ,μ,x,v,R,hφ,hμ,hs,hr,law,hv,rfl,rfl,fun h => full_mass hv R rfl rfl (hf h)⟩

end SecantCubic.Cut.Slot
