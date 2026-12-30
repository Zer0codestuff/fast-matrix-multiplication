import SecantCubic.ColorTransform

/-!
# From simultaneous Fourier support to the exact cost of a selected tail
-/
noncomputable section
namespace SecantCubic.Cut
open Finset Equiv Selection YoungIdem YoungPieri SignedModel YD
open scoped Classical

variable {κ : CubicFormat} {p t : ℕ} {ι : Type}

theorem column_sum {u v : CubicState κ} {S : Finset (Fin u.p)} (ht : u.Tail S v)
    (c : κ.Color) (μ ν : YoungDiagram)
    (hu : μ.colLen = fun j => u.n (c,j)) (hv : ν.colLen = fun j => v.n (c,j))
    (g : ℝ → ℝ) :
    ∑ i ∈ Strip.changes u v with i.1 = c, g (cellContent (v.n i,i.2)) =
      ∑ x ∈ μ.cells \ ν.cells, g (cellContent x) := by
  have mem (i j : ℕ) : (i,j) ∈ μ.cells \ ν.cells ↔
      i = v.n (c,j) ∧ (c,j) ∈ Strip.changes u v := by
    simp only [mem_sdiff,YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen,hu,hv]
    rw [Strip.drop ht (c,j)]
    by_cases h : (c,j) ∈ Strip.changes u v <;> simp [h]; omega
  refine sum_bij (fun i _ => (v.n i,i.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a,j⟩ h
    obtain ⟨hj,rfl⟩ := mem_filter.mp h
    exact (mem _ _).mpr ⟨rfl,hj⟩
  · intro a ha b hb he
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) (Prod.mk.inj he).2
  · rintro ⟨i,j⟩ h
    obtain ⟨rfl,hj⟩ := (mem _ _).mp h
    exact ⟨(c,j),mem_filter.mpr ⟨hj,rfl⟩,rfl⟩

theorem branch_sum (h : t ≤ p) (b : Basis κ p) (c : κ.Color) (g : ℝ → ℝ) :
    ∑ x ∈ (b c).1.1.cells \ (branchShape h b c).1.cells, g (cellContent x) =
      ∑ k ∈ suffixSet (Length p c) (Length t c), g (boxContent k (b c)) := by
  let e := branchEquiv (length_le h c) (b c).1
  obtain ⟨⟨ν,T,S⟩,he⟩ := e.symm.surjective (b c).2.2
  have hn : branchShape h b c = ν.1 := by
    change (e _).1.1 = _
    rw [← he,Equiv.apply_symm_apply]
  change glue ν.2 T S = (b c).2.2 at he
  rw [hn]
  have hs := suffix_jm_sum_eq_strip (length_le h c) (b c).1 ν T S
    (fun z => (g (z : ℝ) : ℂ))
  rw [he] at hs
  simpa only [Complex.re_sum,Complex.ofReal_re,boxContent,suffixSet] using
    congrArg Complex.re hs.symm

abbrev Head (κ : CubicFormat) (p t : ℕ) :=
  (c : κ.Color) × ↥(suffixSet (Length p c) (Length t c))

def contentAt (b : Basis κ p) (k : Head κ p t) := boxContent k.2.val (b k.1)

theorem Model.supported_tail (u : CubicState κ) (hu : u.Selected) (ht : t < u.p)
    (M : Model κ u.p (fun c => u.n (c,0)) ι) (b : Basis κ u.p) (i : ι)
    (hn : transform κ u.p ι (M.map (cubicProject (last u.p t) u.f)) (b,i) ≠ 0) :
    ∃ v : CubicState κ, u.Tail (last u.p t) v ∧ v.Selected ∧ v.p = t ∧
      ∀ g : ℝ → ℝ, ∑ a ∈ Strip.changes u v, g (cellContent (v.n a,a.2)) =
        ∑ k : Head κ u.p t, g (contentAt b k) := by
  let L := (univ : Finset κ.Color).toList
  obtain ⟨v,hv,hs,hp,he⟩ := tail_of_support u hu ht _ L (M.joint b i ht.le L _ hn)
  refine ⟨v,hv,hs,hp,fun g => ?_⟩
  rw [← sum_fiberwise _ Prod.fst,Fintype.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  have hm : (b c).1.1.colLen = fun j => u.n (c,j) := by
    apply Selection.Selected.central_shape (Selection.slotOrder u.p c) hu
    intro hz
    apply hn
    rw [← M.central b i c,← typeMap_apply,Transport.project,typeMap_apply,hz]
    have h0 : cubicProject (last u.p t)
        (0 : CubicForm κ (fun d => u.n (d,0)) (Fin u.p)) = 0 := by
      funext w; simp [cubicProject]
    rw [h0,map_zero,map_zero]
    rfl
  rw [column_sum hv c _ _ hm (he c (by simp [L])),branch_sum]
  exact sum_attach _ (fun k => g (boxContent k (b c))) |>.symm

variable [Fintype ι]

def defect (X : Space κ p ι) (k : Head κ p t) (a : ℝ) :=
  (∑ j ∈ earlier k.2.val, translate k.1 (swap j k.2.val) X) - (a : ℂ) • X

theorem defect_mass (X : Space κ p ι) (k : Head κ p t) (a : ℝ) :
    ∑ b : Basis κ p × ι, |contentAt b.1 k - a| ^ 2 * ‖transform κ p ι X b‖ ^ 2 =
      massSq (defect X k a) := by
  rw [← transform_mass]
  refine sum_congr rfl fun ⟨b,i⟩ _ => ?_
  have he : transform κ p ι (defect X k a) (b,i) =
      ((contentAt b k - a : ℝ) : ℂ) * transform κ p ι X (b,i) := by
    rw [defect,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,transform_star,
      Complex.ofReal_sub,sub_mul]
    rfl
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]

theorem Model.transfer (u : CubicState κ) (hu : u.Selected) (ht : t < u.p)
    (M : Model κ u.p (fun c => u.n (c,0)) ι)
    (X : Space κ u.p ι) (a : Head κ u.p t → ℝ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hover : η ≤ ‖inner X (M.map (cubicProject (last u.p t) u.f))‖)
    (hm : massSq (M.map (cubicProject (last u.p t) u.f)) ≤ 1)
    (he : ∑ k, massSq (defect X k (a k)) < δ^2 * η^2) :
    ∃ (v : CubicState κ) (w : Head κ u.p t → ℝ),
      u.Tail (last u.p t) v ∧ v.Selected ∧ v.p = t ∧
      (∀ k, |w k - a k| < δ) ∧
      ∀ g : ℝ → ℝ, ∑ i ∈ Strip.changes u v, g (cellContent (v.n i,i.2)) =
        ∑ k, g (w k) := by
  let G := M.map (cubicProject (last u.p t) u.f)
  obtain ⟨⟨b,i⟩,_,hy,hb⟩ := joint_support (transform κ u.p ι X) (transform κ u.p ι G)
    (fun k l => contentAt l.1 k - a k) hη
    (by rw [transform_inner]; exact hover) (by rw [transform_mass]; exact hm)
    (δ := δ) (by simp_rw [defect_mass]; exact he)
  obtain ⟨v,hv,hs,hp,hw⟩ := Model.supported_tail u hu ht M b i hy
  rw [abs_of_pos hδ] at hb
  exact ⟨v,contentAt b,hv,hs,hp,hb,hw⟩

end SecantCubic.Cut
