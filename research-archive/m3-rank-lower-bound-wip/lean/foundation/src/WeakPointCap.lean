import NativeSlice
import PivotRectangle
/-! Weak physical point-capacity in a coordinate chart.
No strong pointcap, partial native f3/f4, or later lemma is used. -/
open scoped BigOperators
namespace M3Native
open M3Foundation M3Conductor
variable {K P Q S I X : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
noncomputable local instance : DecidableEq I := Classical.decEq I
variable [AddCommGroup X] [Module K X] [Module.Finite K X]

/-- Select actual labels forming a basis for a finite literal bank. -/
theorem finset_span_basis (G : Finset I) (v : I → X) :
    ∃ J : Finset I, J ⊆ G ∧
      LinearIndependent K (fun i : {i // i ∈ J} => v i) ∧
      J.card = Module.finrank K (Submodule.span K (Set.range fun i : {i // i ∈ G} => v i)) := by
  classical
  have hempty : LinearIndepOn K v (∅ : Set I) := by
    exact linearIndependent_empty_type
  obtain ⟨J,hJ,_,hsp,hli⟩ := exists_linearIndepOn_extension hempty (Set.empty_subset (G : Set I))
  let L := J.toFinset
  have hL : (L : Set I) = J := Set.coe_toFinset _
  have hsub : L ⊆ G := by
    intro i hi
    exact hJ (by rw [← hL]; exact hi)
  have hi : LinearIndependent K (fun i : {i // i ∈ L} => v i) := by
    change LinearIndepOn K v (L : Set I)
    rw [hL]
    exact hli
  have he : Submodule.span K (Set.range fun i : {i // i ∈ L} => v i) =
      Submodule.span K (Set.range fun i : {i // i ∈ G} => v i) := by
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro x ⟨i,rfl⟩
      exact Submodule.subset_span ⟨⟨i,hsub i.property⟩,rfl⟩
    · rintro x ⟨i,rfl⟩
      have hm := hsp (Set.mem_image_of_mem v i.property)
      have hset : v '' J = Set.range (fun j : {j // j ∈ L} => v j) := by
        rw [← hL]
        ext x
        constructor
        · rintro ⟨a,ha,rfl⟩; exact ⟨⟨a,ha⟩,rfl⟩
        · rintro ⟨a,rfl⟩; exact ⟨a,a.property,rfl⟩
      rw [hset] at hm
      exact hm
  refine ⟨L,hsub,hi,?_⟩
  rw [← he,finrank_span_eq_card hi,Fintype.card_coe]

/-- The literal removed columns of W outside the fixed point group. -/
noncomputable def outsideLane (T : MatrixTape K (Option P) Q S I) (I0 : Finset I) :
    Submodule K (S → K) :=
  Submodule.span K (Set.range fun i : {i // i ∈ Finset.univ \ I0} => fun s => T.W i s none)

def laneTestLin : (S → K) →ₗ[K] Matrix (Option P) S K where
  toFun r p s := if p = none then r s else 0
  map_add' a b := by
    ext p s
    change (if p=none then a s+b s else 0) = (if p=none then a s else 0)+(if p=none then b s else 0)
    cases p <;> simp
  map_smul' a b := by
    ext p s
    change (if p=none then a*b s else 0) = a*(if p=none then b s else 0)
    cases p <;> simp

theorem lane_gamma (T : MatrixTape K (Option P) Q S I) (r : S → K) (i : I) :
    T.gamma (laneTestLin (P := P) r) i = dotProduct r (fun s => T.W i s none) := by
  classical
  change (∑ p : Option P, ∑ s, (if p=none then r s else 0)*T.W i s p) = _
  simp [dotProduct,Fintype.sum_option]

theorem dotLin_surjective : Function.Surjective
    (dotLin : (S → K) →ₗ[K] Module.Dual K (S → K)) := by
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
    (f := (dotLin : (S → K) →ₗ[K] Module.Dual K (S → K)))).mp dotLin_injective

def laneAnnihilator (L : Submodule K (S → K)) :
    Submodule K (S → K) := L.dualAnnihilator.comap dotLin

theorem laneAnnihilator_finrank (L : Submodule K (S → K)) :
    Module.finrank K (laneAnnihilator L) + Module.finrank K L = Fintype.card S := by
  have he := (Submodule.equivMapOfInjective _ dotLin_injective (laneAnnihilator L)).finrank_eq
  have hmap : (laneAnnihilator L).map dotLin = L.dualAnnihilator := by
    exact Submodule.map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr dotLin_surjective]; exact le_top)
  rw [hmap] at he
  have hh := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  rw [Module.finrank_fintype_fun_eq_card] at hh
  omega

theorem laneTest_supported (T : MatrixTape K (Option P) Q S I)
    (I0 : Finset I) :
    supported T I0 ((laneAnnihilator (outsideLane T I0)).map (laneTestLin (P := P))) := by
  classical
  intro C hC i hi
  obtain ⟨r,hr,rfl⟩ := Submodule.mem_map.mp hC
  rw [lane_gamma]
  have hmem : (fun s => T.W i s none) ∈ outsideLane T I0 :=
    Submodule.subset_span ⟨⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hi⟩⟩,rfl⟩
  exact (Submodule.mem_dualAnnihilator (dotLin r)).mp hr _ hmem

theorem laneAnnihilator_le_rowAggregate (H : Submodule K (S → K)) :
    H ≤ rowAggregate (H.map (laneTestLin (P := P))) := by
  intro r hr
  apply Submodule.subset_span
  refine ⟨(laneTestLin (P := P) r).transpose,?_,none,?_⟩
  · exact Submodule.mem_map.mpr ⟨_,Submodule.mem_map.mpr ⟨r,hr,rfl⟩,rfl⟩
  · funext s; rfl

theorem lane_mass {T : MatrixTape K (Option P) Q S I} (h : T.BrentExact)
    (I0 : Finset I) :
    Fintype.card Q * Module.finrank K (laneAnnihilator (outsideLane T I0)) ≤ I0.card := by
  have hd := Submodule.finrank_mono (laneAnnihilator_le_rowAggregate (P := P)
    (laneAnnihilator (outsideLane T I0)))
  have hV := row_mass_to_V h I0 _ (laneTest_supported T I0)
  have hV' : Module.finrank K (activeV T I0) ≤ I0.card := by
    have hh := finrank_range_le_card (R := K) (fun i : {i // i ∈ I0} => T.V i)
    rw [Fintype.card_coe] at hh
    exact hh
  exact le_trans (Nat.mul_le_mul_left _ hd) (le_trans hV hV')

/-- Exact point-to-rectangle budget, stated constructively using the
selected actual pivot labels rather than any rank oracle. -/
theorem lane_budget_rect {T : MatrixTape K (Option P) Q S I} (h : T.BrentExact)
    (I0 : Finset I) (hz : ∀ i ∈ I0, ∀ p q, T.U i (some p) q = 0) :
    ∃ (J : Finset I) (T' : MatrixTape K P Q S ↥(Finset.univ \ (I0 ∪ J))),
      Disjoint I0 J ∧ T'.BrentExact ∧
      J.card = Module.finrank K (outsideLane T I0) ∧
      Fintype.card ↥(Finset.univ \ (I0 ∪ J)) + I0.card + J.card = Fintype.card I := by
  classical
  obtain ⟨J,hJ,hli,hcard⟩ :=
    finset_span_basis (K := K) (Finset.univ \ I0) (fun i : I => fun s => T.W i s none)
  obtain ⟨T',hT',_,_⟩ := h.exists_pivot_rectangle I0 J hz hli
  have hd : Disjoint I0 J := by
    apply Finset.disjoint_left.mpr
    intro i hiI hiJ
    exact (Finset.mem_sdiff.mp (hJ hiJ)).2 hiI
  refine ⟨J,T',hd,hT',hcard,?_⟩
  rw [Fintype.card_coe,Finset.card_sdiff,Finset.inter_univ,
    Finset.card_union_of_disjoint hd,Finset.card_univ]
  have hle := Finset.card_le_univ (I0 ∪ J)
  rw [Finset.card_union_of_disjoint hd] at hle
  omega

/-- Weak point-capacity 4 in the coordinate chart for the length-21 square tape. -/
theorem weak_point4_coordinate [Nonempty P] [Nonempty Q] [Nonempty S]
    {T : MatrixTape K (Option P) Q S I} (h : T.BrentExact)
    (hp : Fintype.card P = 2) (hq : Fintype.card Q = 3) (hs : Fintype.card S = 3)
    (hr : Fintype.card I ≤ 21) (I0 : Finset I)
    (hz : ∀ i ∈ I0, ∀ p q, T.U i (some p) q = 0) : I0.card ≤ 4 := by
  classical
  obtain ⟨J,T',_,hT',hJ,hcard⟩ := lane_budget_rect h I0 hz
  have ht := hT'.rotate.rotate.rect323_allFields hs hp hq
  have hm := lane_mass h I0
  rw [hq] at hm
  have hd := laneAnnihilator_finrank (outsideLane T I0)
  rw [hs] at hd
  omega

/-- Weak point-capacity 2 for the length-15 rectangular tape with
physical dimensions (3,2,3). -/
theorem weak_point2_coordinate [Nonempty P] [Nonempty Q] [Nonempty S]
    {T : MatrixTape K (Option P) Q S I} (h : T.BrentExact)
    (hp : Fintype.card P = 2) (hq : Fintype.card Q = 2) (hs : Fintype.card S = 3)
    (hr : Fintype.card I ≤ 15) (I0 : Finset I)
    (hz : ∀ i ∈ I0, ∀ p q, T.U i (some p) q = 0) : I0.card ≤ 2 := by
  classical
  obtain ⟨J,T',_,hT',hJ,hcard⟩ := lane_budget_rect h I0 hz
  have ht := hT'.rect223_allFields hp hq hs
  have hm := lane_mass h I0
  rw [hq] at hm
  have hd := laneAnnihilator_finrank (outsideLane T I0)
  rw [hs] at hd
  omega

#print axioms finset_span_basis
#print axioms laneAnnihilator_finrank
#print axioms lane_mass
#print axioms lane_budget_rect
#print axioms weak_point4_coordinate
#print axioms weak_point2_coordinate
end M3Native
