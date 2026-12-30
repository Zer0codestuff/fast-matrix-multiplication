import SecantCubic.PrefixRestriction

/-!
# Selected tails from joint prefix support

Test all colors on the same projected vector. Pin a nonzero coefficient
only after applying the prefix projectors. On the shorter word these
projectors are equivariant transports, so extremal selection preserves
their shapes and every surviving cover lifts back to the original form.
-/
noncomputable section
namespace SecantCubic.Cut
open Finset Equiv Selection YoungIdem YoungPieri SignedModel YD
open scoped Classical

variable {κ : CubicFormat} {D E : κ.Color → ℕ} {p t : ℕ}

def typeMap {c : κ.Color} (e : Order p c) (D : κ.Color → ℕ) (μ : YDiag (Length p c)) :
    Transport κ p D D :=
  onStrand e (centralIdem (tensorRep (Length p c) (D c)) μ) fun π g => by
    have he := centralIdem_comm (tensorRep (Length p c) (D c)) μ π
    exact DFunLike.congr_fun he g

theorem typeMap_apply {c : κ.Color} (e : Order p c) (μ : YDiag (Length p c))
    (f : CubicForm κ D (Fin p)) :
    (typeMap e D μ).map f = centralIdem (strandRep e D) μ f :=
  funext fun w => (central_slice e μ f w).symm

theorem lift_cover (h : t ≤ p) (hs : (last p t).Nonempty)
    (f : CubicForm κ D (Fin p)) (z : CubicWord κ D (Fin p))
    (M : Transport κ t D E) (L : List (Finset (Fin t))) (hl : CubicCover univ L)
    (hn : cubicProjections L (M.map (pin h z (cubicProject (last p t) f))) ≠ 0) :
    CubicCover univ (last p t :: L.map (grow h)) ∧
    cubicProjections (L.map (grow h)) (cubicProject (last p t) f) ≠ 0 := by
  refine ⟨CubicCover.cons (subset_univ _) hs ?_,?_⟩
  · rw [← rest h]
    exact grow_cover h hl
  · have e (l : List (Finset (Fin t))) (g : CubicForm κ D (Fin t)) :
        cubicProjections l (M.map g) = M.map (cubicProjections l g) := by
      induction l generalizing g with
      | nil => rfl
      | cons S l ih => simp only [cubicProjections,← M.project,ih]
    intro hz
    apply hn
    rw [e,← pin_list,hz,map_zero,map_zero]

theorem projected_strip (u : CubicState κ) (hu : u.Selected) (ht : t ≤ u.p)
    (c : κ.Color) (ν : YDiag (Length t c))
    (hn : centralIdem (prefixRep (strandRep (Selection.slotOrder u.p c) _) (length_le ht c))
      ν (cubicProject (last u.p t) u.f) ≠ 0) :
    IsHorizStrip ν.1 (u.diagram c).1 := by
  have he : Length t c + Length (u.p - t) c = Length u.p c := by
    unfold Length
    rw [← Nat.mul_add, Nat.add_sub_of_le ht]
  obtain ⟨w,hw⟩ := Function.ne_iff.mp hn
  refine prefix_support_strip _ _ (length_le ht c) he ν _ (LinearMap.proj w) ?_
    (fun i hi => suffix_fixed c he _ u.f) hw
  rw [← typeMap_apply,Transport.project,typeMap_apply,u.selected_type hu]

abbrev Shapes (κ : CubicFormat) (t : ℕ) := (c : κ.Color) → YDiag (Length t c)

def restrictTypes (h : t ≤ p) (ν : Shapes κ t) (D : κ.Color → ℕ) :
    List κ.Color → Module.End ℂ (CubicForm κ D (Fin p))
  | [] => 1
  | c :: l => centralIdem
      (prefixRep (strandRep (Selection.slotOrder p c) D) (length_le h c)) (ν c) *
        restrictTypes h ν D l

def selectTypes (ν : Shapes κ t) (D : κ.Color → ℕ) : List κ.Color → Transport κ t D D
  | [] => Transport.refl κ t D
  | c :: l => (selectTypes ν D l).thenMap (typeMap (Selection.slotOrder t c) D (ν c))

theorem pin_types (h : t ≤ p) (ν : Shapes κ t) (z : CubicWord κ D (Fin p))
    (L : List κ.Color) (f : CubicForm κ D (Fin p)) :
    pin h z (restrictTypes h ν D L f) = (selectTypes ν D L).map (pin h z f) := by
  induction L with
  | nil => rfl
  | cons c l ih =>
    simp only [restrictTypes, mul_apply_eq_comp, prefix_central, ih, selectTypes,
      Transport.thenMap, LinearMap.comp_apply, typeMap_apply]

theorem selectTypes_fixed (ν : Shapes κ t) (L : List κ.Color) (f : CubicForm κ D (Fin t))
    (c : κ.Color) (hc : c ∈ L) :
    centralIdem (strandRep (Selection.slotOrder t c) D) (ν c)
      ((selectTypes ν D L).map f) = (selectTypes ν D L).map f := by
  induction L with
  | nil => simp at hc
  | cons d l ih =>
    simp only [selectTypes, Transport.thenMap, LinearMap.comp_apply]
    rcases List.mem_cons.mp hc with rfl | h
    · simp only [typeMap_apply]
      rw [← mul_apply_eq_comp, centralIdem_mul, ite_eq_left rfl]
    · rw [← Transport.central,ih h]


/-- Any nonzero equivariant image after pinning gives a selected tail.
The resulting shape lies in the central support of the original prefix. -/
theorem tail_of_image (u : CubicState κ) (hu : u.Selected) (ht : t < u.p)
    (z : CubicWord κ (fun c => u.n (c,0)) (Fin u.p))
    (M : Transport κ t (fun c => u.n (c,0)) E)
    (hn : M.map (pin ht.le z (cubicProject (last u.p t) u.f)) ≠ 0) :
    ∃ v : CubicState κ, u.Tail (last u.p t) v ∧ v.Selected ∧ v.p = t ∧
      ∀ (c : κ.Color) (ν : YDiag (Length t c)),
        centralIdem (strandRep (Selection.slotOrder t c) E) ν
          (M.map (pin ht.le z (cubicProject (last u.p t) u.f))) =
          M.map (pin ht.le z (cubicProject (last u.p t) u.f)) →
        ν.1.colLen = fun j => v.n (c,j) := by
  let g := cubicProject (last u.p t) u.f
  let y := pin ht.le z g
  obtain ⟨n,N,_,hs,hsort,htot,hout,hi,hne⟩ :=
    selected_transport E (M.map y) (M.inv (pin_inv _ _ u.inv)) hn
  let v : CubicState κ := ⟨t,n,hsort,htot,hout,N.map (M.map y),hi,hne⟩
  have hlast : (last u.p t).Nonempty := card_pos.mp (by rw [last_card ht.le]; omega)
  have hg : g ≠ 0 := by
    intro hz
    apply hn
    change M.map (pin ht.le z g) = 0
    rw [hz,map_zero,map_zero]
  refine ⟨v,⟨hlast,hg,?_,?_,?_⟩,hs,rfl,?_⟩
  · change t + _ = _
    rw [last_card ht.le]; omega
  · rintro ⟨c,j⟩
    have hv := v.selected_type hs (Selection.slotOrder t c)
    let P := centralIdem (prefixRep (strandRep (Selection.slotOrder u.p c)
      (fun d => u.n (d,0))) (length_le ht.le c)) (v.diagram c)
    have hp : P g ≠ 0 := by
      intro hz
      apply v.ne
      rw [← hv]
      change centralIdem _ _ (N.map (M.map (pin ht.le z g))) = 0
      rw [← Transport.central,← Transport.central,← prefix_central]
      change N.map (M.map (pin ht.le z (P g))) = 0
      rw [hz,map_zero,map_zero,map_zero]
    have hh := isHorizStrip_iff_colLen.mp (projected_strip u hu ht.le c (v.diagram c) hp) j
    rw [u.diagram_cols,v.diagram_cols] at hh
    exact hh
  · intro L hl hL
    obtain ⟨ha,hb⟩ := lift_cover ht.le hlast u.f z (M.thenMap N) L hl hL
    exact ⟨L.map (grow ht.le),ha,List.length_map _,hb⟩
  · intro c ν hν
    apply Selection.Selected.central_shape (Selection.slotOrder t c) hs ν
    rw [← Transport.central,hν]
    exact hne

theorem tail_of_projection (u : CubicState κ) (hu : u.Selected) (ht : t < u.p)
    (hn : cubicProject (last u.p t) u.f ≠ 0) :
    ∃ v : CubicState κ, u.Tail (last u.p t) v ∧ v.Selected ∧ v.p = t := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hn
  have hp : pin ht.le z (cubicProject (last u.p t) u.f) ≠ 0 := by
    intro h
    apply hz
    have e := congrFun h (front t ht.le z)
    change cubicProject _ u.f (fill ht.le z (front t ht.le z)) = 0 at e
    rwa [fill_front] at e
  obtain ⟨v,hv,hs,he,_⟩ := tail_of_image u hu ht z (Transport.refl κ t _) hp
  exact ⟨v,hv,hs,he⟩

/-- All prescribed colors must occur together. Marginal support on
separate vectors is not sufficient. -/
theorem tail_of_support (u : CubicState κ) (hu : u.Selected) (ht : t < u.p)
    (ν : Shapes κ t) (L : List κ.Color)
    (hn : restrictTypes ht.le ν _ L (cubicProject (last u.p t) u.f) ≠ 0) :
    ∃ v : CubicState κ, u.Tail (last u.p t) v ∧ v.Selected ∧ v.p = t ∧
      ∀ c ∈ L, (ν c).1.colLen = fun j => v.n (c,j) := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hn
  have hp : (selectTypes ν _ L).map (pin ht.le z (cubicProject (last u.p t) u.f)) ≠ 0 := by
    rw [← pin_types]
    intro h
    apply hz
    have e := congrFun h (front t ht.le z)
    change restrictTypes _ ν _ L _ (fill ht.le z (front t ht.le z)) = 0 at e
    rwa [fill_front] at e
  obtain ⟨v,hv,hs,he,hν⟩ := tail_of_image u hu ht z _ hp
  exact ⟨v,hv,hs,he,fun c hc => hν c (ν c) (selectTypes_fixed ν L _ c hc)⟩

end SecantCubic.Cut
