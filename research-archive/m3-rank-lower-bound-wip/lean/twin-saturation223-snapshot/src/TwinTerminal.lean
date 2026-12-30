import TwinSandwich
import TwinSharedSpan
import CapacityIntegration
import AtomAxes

/-! Local twin-saturated exclusion. The only remaining hypotheses for
a physical graph instance are literal station supports and inferred
annihilator label planes. -/
open scoped Matrix BigOperators
namespace M3Twin
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

structure TwinSetup (T:Tape) where
  a : Fin 3→K
  r : Fin 3→K
  q : Fin 3→K
  p : Fin 3→K
  t : Fin 2→Fin 3→K
  b : Fin 2→Fin 3→K
  ha : a≠0
  hr : r≠0
  hq : q≠0
  hp : p≠0
  ht : ∀j,t j≠0
  hb : ∀j,b j≠0
  C3 : (activeSlice T (Matrix.vecMulVec a r)).card=3
  A3 : (activeSlice T.rotate (Matrix.vecMulVec q p)).card=3
  B3 : ∀j,(activeSlice T.rotate.rotate (Matrix.vecMulVec (t j) (b j))).card=3
  hit : (activeSlice T.rotate (Matrix.vecMulVec q p) ∩
    activeSlice T (Matrix.vecMulVec a r)).Nonempty
  IC : Finset I
  IA : Finset I
  IC8 : IC.card=8
  IA8 : IA.card=8
  ICzero : ∀i∈IC,wRow T r i=0
  IAzero : ∀i∈IA,wRow T.reverse q i=0
  commonExterior : ∀i,(i∉IC∧i∉activeSlice T (Matrix.vecMulVec a r))↔
    (i∉IA∧i∉activeSlice T.rotate (Matrix.vecMulVec q p))
  cover : ∀ i,(i∉IC∧i∉activeSlice T (Matrix.vecMulVec a r)) ∨
    i∈activeSlice T (Matrix.vecMulVec a r) ∨
    i∈activeSlice T.rotate (Matrix.vecMulVec q p) ∨
    ∃ j:Fin 2,i∈activeSlice T.rotate.rotate (Matrix.vecMulVec (t j) (b j))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem twin_saturated_impossible {T:Tape} (h:T.IsMinimal) (hI:Fintype.card I=21)
    (D:TwinSetup T) : False := by
  classical
  have hle:Fintype.card I≤21:=hI.le
  obtain ⟨C⟩:=saturated_W_plane8_full_split h (by simp) (by simp) (by simp) hI
    (exact_plane_capacity8 h.1.rotate.rotate hle)
    (exact_point_capacity3 h.1.reverse.rotate hle) (exact_fullrow_four_capacity h.1 hle)
    D.a D.r D.ha D.hr D.C3 D.IC D.IC8 D.ICzero
  have hrmin:=minimal_reverse h
  obtain ⟨A⟩:=saturated_W_plane8_full_split hrmin (by simp) (by simp) (by simp) hI
    (exact_plane_capacity8 hrmin.1.rotate.rotate hle)
    (exact_point_capacity3 hrmin.1.reverse.rotate hle) (exact_fullrow_four_capacity hrmin.1 hle)
    D.p D.q D.hp D.hq (by rw [reverse_outer_slice];exact D.A3) D.IA D.IA8 D.IAzero
  have hpa:dotProduct D.p D.a≠0:=by
    intro hz
    obtain ⟨j,hj⟩:=D.hit
    exact Finset.disjoint_left.mp
      ((opposite_pairing_zero_iff_disjoint h.1 D.q D.p D.a D.r D.hq D.ha D.hr (by simp) D.C3).mp hz)
      (Finset.mem_inter.mp hj).1 (Finset.mem_inter.mp hj).2
  obtain ⟨u,v,hpu,hpv,hw0u,hw1u,hw0v,hw1v,hprojA⟩ :=
    twin_group_match T D.a D.r D.q D.p D.IC D.IA C A hpa D.commonExterior
  have hmember:=shared_dyad_in_group h.1 D.a D.r D.q D.ha D.hr D.C3 D.IC D.ICzero C u hw0u hw1u
  obtain ⟨i,hi⟩:=D.hit
  have h4:=twin_literal_span_four h.1 hle D.a D.r D.q D.p D.ha D.hr D.hq D.hp D.C3 D.A3 D.IC C
    i (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hi).1 hmember
  let E:Submodule K (Matrix (Fin 3) (Fin 3) K):=
    pointBank D.q⊔rowOnlyBank (K∙D.r)⊔activeV T (C.group 0)
  have hE:Module.finrank K E≤6:=
    point_union_finrank_le_six (activeV T (C.group 0)) D.q D.r h4 hprojA (C.projectedFive 0).le
  apply annihilator_two_stations h.1 E hE u (C.normal 0) hw0u D.t D.b
  intro j
  rcases D.cover j with hj|hj|hj|⟨k,hk⟩
  · rcases Finset.mem_union.mp ((C.exterior j).mpr hj) with h0|h1
    · exact Or.inl ((show activeV T (C.group 0)≤E from le_sup_right) (Submodule.subset_span ⟨⟨j,h0⟩,rfl⟩))
    · right;left
      exact (wRow_eq_zero_iff T.rotate (C.normal 0) j).mpr
        (C.companion 1 0 (by decide) j h1)
  · left
    have hv : T.V j∈rowOnlyBank (K∙D.r) :=
      rankOne_support3_transpose_bank h.1 D.a D.r D.ha D.hr (by simp) D.C3 j hj
    have he : rowOnlyBank (P:=Fin 3) (K∙D.r)≤E := by
      change rowOnlyBank (K∙D.r)≤pointBank D.q⊔rowOnlyBank (K∙D.r)⊔activeV T (C.group 0)
      exact le_sup_right.trans le_sup_left
    exact he hv
  · left
    have hh:T.V j∈pointBank D.q:=by
      rw [←rankOne_support3_bank h.1.rotate D.q D.p D.hq D.hp (by simp) D.A3]
      exact activeU_mem T.rotate _ j hj
    have he : pointBank (Q:=Fin 3) D.q≤E := by
      change pointBank D.q≤pointBank D.q⊔rowOnlyBank (K∙D.r)⊔activeV T (C.group 0)
      exact le_sup_left.trans le_sup_left
    exact he hh
  · right;right
    refine ⟨k,?_,?_⟩
    · rw [←rankOne_support3_bank h.1.rotate.rotate (D.t k) (D.b k) (D.ht k) (D.hb k) (by simp) (D.B3 k)]
      exact activeU_mem T.rotate.rotate _ j hk
    · exact rankOne_support3_transpose_bank h.1.rotate.rotate (D.t k) (D.b k) (D.ht k) (D.hb k) (by simp) (D.B3 k) j hk

#print axioms twin_saturated_impossible
end M3Twin
