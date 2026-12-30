import ShortRelations
/-! Geometry of a hypothetical four-label physical point in a minimal
length-21 tape, in an explicit coordinate chart. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty P] [Nonempty Q] [Nonempty S]

def dropRowLin : Matrix (Option P) Q K →ₗ[K] Matrix P Q K where
  toFun A p q := A (some p) q
  map_add' A B := rfl
  map_smul' a A := rfl

def barU (T : MatrixTape K (Option P) Q S I) (i : I) : Matrix P Q K :=
  dropRowLin (T.U i)

def dColumn (T : MatrixTape K (Option P) Q S I) (i : I) : S→K :=
  fun s => T.W i s none

noncomputable def pointLabels (T : MatrixTape K (Option P) Q S I) : Finset I :=
  T.kernelLabels (dropRowLin : Matrix (Option P) Q K →ₗ[K] Matrix P Q K)

theorem pointLabels_cap (T : MatrixTape K (Option P) Q S I) (h : T.BrentExact)
    (hp : Fintype.card P=2) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (hr : Fintype.card I≤21) : (pointLabels T).card≤4 := by
  apply weak_point4_coordinate h hp hq hs hr (pointLabels T)
  intro i hi p q
  have hh := (MatrixTape.mem_kernelLabels T (dropRowLin : Matrix (Option P) Q K →ₗ[K] Matrix P Q K) i).mp hi
  exact congrFun (congrFun hh p) q

theorem outside_point_nonzero (T : MatrixTape K (Option P) Q S I)
    (i : I) (hi : i∉pointLabels T) : barU T i≠0 := by
  intro he
  exact hi ((MatrixTape.mem_kernelLabels T (dropRowLin : Matrix (Option P) Q K →ₗ[K] Matrix P Q K) i).mpr he)

theorem pointLabels_zero (T : MatrixTape K (Option P) Q S I)
    (i : I) (hi : i∈pointLabels T) : barU T i=0 :=
  (MatrixTape.mem_kernelLabels T (dropRowLin : Matrix (Option P) Q K →ₗ[K] Matrix P Q K) i).mp hi

theorem offender_lane_dim {T : MatrixTape K (Option P) Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=2) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (hr : Fintype.card I=21) (h4 : (pointLabels T).card=4) :
    Module.finrank K (outsideLane T (pointLabels T))=2 := by
  classical
  let I0 := pointLabels T
  have hz : ∀ i∈I0,∀ p q,T.U i (some p) q=0 := by
    intro i hi p q
    exact congrFun (congrFun (pointLabels_zero T i hi) p) q
  obtain ⟨J,T',_,hT',hJ,hcard⟩ := lane_budget_rect h I0 hz
  have hh := hT'.rotate.rotate.rect323_allFields hs hp hq
  have hm := lane_mass h I0
  rw [hq] at hm
  have hd := laneAnnihilator_finrank (outsideLane T I0)
  rw [hs] at hd
  change I0.card=4 at h4
  change Module.finrank K (outsideLane T I0)=2
  omega

theorem dColumn_mem_outsideLane (T : MatrixTape K (Option P) Q S I)
    (i : I) (hi : i∉pointLabels T) :
    dColumn T i∈outsideLane T (pointLabels T) := by
  classical
  exact Submodule.subset_span ⟨⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hi⟩⟩,rfl⟩

theorem offender_zero_columns_cap {T : MatrixTape K (Option P) Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=2) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (hr : Fintype.card I≤21) (G : Finset I) (hz : ∀ i∈G,dColumn T i=0) : G.card≤9 := by
  classical
  let H := (LinearMap.proj none : (Option P→K)→ₗ[K] K).ker
  have hsurj : Function.Surjective (LinearMap.proj none : (Option P→K)→ₗ[K] K) := by
    intro c; exact ⟨Pi.single none c,by simp⟩
  have hH : Module.finrank K H=2 := by
    have hh := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj none : (Option P→K)→ₗ[K] K)
    rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,Module.finrank_self,
      Module.finrank_fintype_fun_eq_card,Fintype.card_option,hp] at hh
    change 1+Module.finrank K H=2+1 at hh
    omega
  have hp' : Fintype.card (Option P)=3 := by simp [hp]
  have hG : planeGroup T.reverse H G := by
    intro i hi s
    apply LinearMap.mem_ker.mpr
    exact congrFun (hz i hi) s
  exact weak_plane9 h.reverse hp' hs hq hr H hH G hG

theorem minimal_V_nonzero {T : MatrixTape K (Option P) Q S I} (h : T.IsMinimal)
    (i : I) : T.V i≠0 := by
  intro he
  exact h.no_zero_product i (by intro p q q' s s' p'; simp [he])

theorem projected_slice_relation {T : MatrixTape K (Option P) Q S I} (h : T.BrentExact)
    (r : S→K) (p : P) (q q' : Q) (s : S) :
    ∑ i,dotProduct r (dColumn T i)*barU T i p q*T.V i q' s=0 := by
  classical
  let C := laneTestLin (P := P) r
  have hh := h.slice C (some p) q q' s
  have hC : C (some p) s=0 := rfl
  rw [hC,ite_self] at hh
  change (∑ i,T.gamma (laneTestLin (P := P) r) i*T.U i (some p) q*T.V i q' s)=0 at hh
  simp_rw [lane_gamma] at hh
  exact hh

#print axioms pointLabels_cap
#print axioms offender_lane_dim
#print axioms offender_zero_columns_cap
#print axioms projected_slice_relation
end M3Native
