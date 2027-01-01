import FullPointSixNativeThree
import RestrictedTape

/-! Full physical rowbank plus at most three additional dimensions
holds at most ten labels. This capacity uses the exact native
three-space projection theorem, not sharp arbitrary span-four. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Native M3PlaneFilter M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def FullRowSixCapacity (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I):Prop :=
  ∀ r:Fin 3→K,r≠0→∀ M:Submodule K (FullPointMat K),
    rowOnlyBank (K∙r)≤M→Module.finrank K M≤6→
      ∀ L:Finset I,(∀ i∈L,T.V i∈M)→L.card≤10

theorem exact_fullrow_six_capacity
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact) (hi:Fintype.card I≤21) :
    FullRowSixCapacity T := by
  intro r hr M hrow hM L hL
  by_contra! hbig
  have hM6:Module.finrank K M=6:=by
    by_cases hm:Module.finrank K M≤5
    · have hcap:=exact_fullrow_five_capacity h hi r hr M hrow hm L hL
      omega
    · omega
  let E:=normalTests M
  have he:Module.finrank K E=3:=by
    have hh:=normalTests_finrank M
    rw [hM6] at hh
    change Module.finrank K E+6=3*3 at hh
    omega
  have hplane:∀ B∈E,leftApply r B=0 := by
    intro B hB
    apply (leftApply_zero_iff_ann_rowBank r B).mpr
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro V hV
    exact (mem_normalTests M B).mp hB _ (hrow hV)
  let G:Finset I:=Finset.univ.filter (fun i=>∃ B∈E,T.beta B i≠0)
  have hGsub:G⊆Finset.univ\L:=by
    intro i hiG
    obtain ⟨_,B,hB,hβ⟩:=Finset.mem_filter.mp hiG
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hiL
    exact hβ (T.beta_zero_of_normal M B hB i (hL i hiL))
  have hG:G.card≤10:=by
    have hh:=Finset.card_le_card hGsub
    rw [Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ L),Finset.card_univ] at hh
    omega
  have hE:supported T.rotate.rotate G E:=by
    intro B hB i hnot
    by_contra hn
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,B,hB,hn⟩)
  have hactive:∀ i∈G,∃ B∈E,T.beta B i≠0:=fun i hi=>(Finset.mem_filter.mp hi).2
  exact native_three_plane_support_many_impossible T h hi r hr E he hplane G hG hE hactive

set_option pp.fullNames true
#print axioms exact_fullrow_six_capacity
end M3Integration
