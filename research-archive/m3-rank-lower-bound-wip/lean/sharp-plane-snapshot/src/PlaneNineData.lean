import WeakPlane

/-! Equality data for the weak physical plane bound. This module does not
assert sharp plane capacity; it extracts the exact nine-label test section
used in both terminal splitter cases. -/
open scoped BigOperators Matrix
namespace M3SharpPlane
open M3Foundation M3Conductor M3Native
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

/-- The projected exterior W-bank and its annihilator test space. -/
def exteriorProjection (T : MatrixTape K P Q S I) (G : Finset I)
    (a b : P → K) [DecidableEq I] : Submodule K ((S→K) × (S→K)) :=
  labelSpan (K := K) (fun i => planeOutput a b (T.W i)) (Finset.univ \ G)

def planeTestSpace (T : MatrixTape K P Q S I) (G : Finset I)
    (a b : P → K) [DecidableEq I] : Submodule K (Matrix P S K) :=
  (planeAnnihilator (exteriorProjection T G a b)).map (pairEmbed b (-a))

theorem planeTestSpace_supported [DecidableEq I]
    (T : MatrixTape K P Q S I) (G : Finset I) (a b : P → K) :
    supported T G (planeTestSpace T G a b) :=
  plane_test_supported T G a b

theorem planeTestSpace_columnBank [DecidableEq I]
    (T : MatrixTape K P Q S I) (G : Finset I) (H : Submodule K (P→K))
    (a b : P→K) (ha : a ∈ H) (hb : b ∈ H) :
    planeTestSpace T G a b ≤ columnBank (Q := S) H := by
  rintro C ⟨v,hv,rfl⟩
  intro s
  change (fun p => b p * v.1 s + (-a) p * v.2 s) ∈ H
  have h1 := H.smul_mem (v.1 s) hb
  have h2 := H.smul_mem (v.2 s) (H.neg_mem ha)
  convert H.add_mem h1 h2 using 1
  funext p
  simp [Pi.smul_apply, smul_eq_mul, mul_comm]

theorem planeTestSpace_colAggregate [DecidableEq I]
    (T : MatrixTape K P Q S I) (G : Finset I) (H : Submodule K (P→K))
    (a b : P→K) (ha : a ∈ H) (hb : b ∈ H) :
    colAggregate (planeTestSpace T G a b) ≤ H := by
  apply Submodule.span_le.mpr
  rintro v ⟨C,hC,s,rfl⟩
  exact (planeTestSpace_columnBank T G H a b ha hb hC) s

/-- Exact equality data: any nine-label physical plane has a three-dimensional
supported test section and the exterior W restriction has dimension three. -/
theorem plane_nine_dimensions [Nonempty Q] [DecidableEq I]
    {T : MatrixTape K P Q S I} (hT : T.BrentExact)
    (hp : Fintype.card P = 3) (hq : Fintype.card Q = 3) (hs : Fintype.card S = 3)
    (hr : Fintype.card I ≤ 21) (H : Submodule K (P→K))
    (G : Finset I) (hG : planeGroup T H G) (h9 : G.card = 9)
    (a b k : P→K) (ha : a∈H) (hb : b∈H)
    (hli : LinearIndependent K (![a,b] : Fin 2 → P → K))
    (hk : k∈laneAnnihilator H) (hk0 : k≠0) :
    Module.finrank K (exteriorProjection T G a b) = 3 ∧
    Module.finrank K (planeTestSpace T G a b) = 3 ∧
    supported T G (planeTestSpace T G a b) ∧
    colAggregate (planeTestSpace T G a b) ≤ H := by
  obtain ⟨ap,bp,hpa,hpb,hqa,hqb⟩ := dual_pair a b hli
  have hbudget := plane_budget hT H G hG a b k ha hb hk hk0
  rw [hq,hs,h9] at hbudget
  change 9+9+Module.finrank K (exteriorProjection T G a b) ≤ Fintype.card I at hbudget
  have hdim := planeAnnihilator_finrank (exteriorProjection T G a b)
  rw [hs] at hdim
  have h1 : dotProduct bp (-a)=0 := by simp [dotProduct_neg,hqa]
  have h2 : dotProduct (-ap) b=0 := by simp [neg_dotProduct,hpb]
  have h3 : dotProduct (-ap) (-a)=1 := by simp [neg_dotProduct,dotProduct_neg,hpa]
  have hi := pairEmbed_injective (Q := S) b (-a) bp (-ap) hqb h1 h2 h3
  have hE := (Submodule.equivMapOfInjective _ hi
    (planeAnnihilator (exteriorProjection T G a b))).finrank_eq
  change Module.finrank K (planeAnnihilator (exteriorProjection T G a b)) =
      Module.finrank K (planeTestSpace T G a b) at hE
  have hEs := planeTestSpace_supported T G a b
  have hEupper : Module.finrank K (planeTestSpace T G a b) ≤ 3 := by
    by_contra hh
    have h4 : 4 ≤ Module.finrank K (planeTestSpace T G a b) := by omega
    have hf := native_f_ge_four hT hp hq hs G (planeTestSpace T G a b) hEs h4
    omega
  refine ⟨?_,?_,hEs,planeTestSpace_colAggregate T G H a b ha hb⟩ <;> omega

/-- Coordinate-free existence of the dimension-three test section. -/
theorem exists_plane_nine_testSpace [Nonempty Q] [DecidableEq I]
    {T : MatrixTape K P Q S I} (hT : T.BrentExact)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (hr : Fintype.card I≤21)
    (H : Submodule K (P→K)) (hH : Module.finrank K H=2)
    (G : Finset I) (hG : planeGroup T H G) (h9 : G.card=9) :
    ∃ E : Submodule K (Matrix P S K), Module.finrank K E=3 ∧
      supported T G E ∧ colAggregate E ≤ H := by
  have hHn : H≠⊥ := by intro he; rw [he,finrank_bot] at hH; omega
  obtain ⟨b,hb,hb0⟩ := (Submodule.ne_bot_iff _).mp hHn
  obtain ⟨a,ha,hli,_⟩ := pair_basis_of_nonzero H hH b hb hb0
  have hkdim := laneAnnihilator_finrank H
  rw [hp,hH] at hkdim
  have hKn : laneAnnihilator H≠⊥ := by
    intro he
    rw [he,finrank_bot] at hkdim
    omega
  obtain ⟨k,hk,hk0⟩ := (Submodule.ne_bot_iff _).mp hKn
  obtain ⟨_,hE,hsup,hcol⟩ := plane_nine_dimensions hT hp hq hs hr H G hG h9 a b k ha hb hli hk hk0
  exact ⟨planeTestSpace T G a b,hE,hsup,hcol⟩

#print axioms planeTestSpace_supported
#print axioms planeTestSpace_columnBank
#print axioms planeTestSpace_colAggregate
#print axioms plane_nine_dimensions
#print axioms exists_plane_nine_testSpace
end M3SharpPlane
