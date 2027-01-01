import RegularI5ThinMomentLine
import CapacityIntegration
import RegularI4AlphaInjective
/-! An actual eight-slot native common-row plane. Whole-plane column
mass is six and a generic single rank-one test activates every slot;
Sylvester therefore bounds the other held literal bank by five. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter M3SharpPlane
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem native_common_row_eight_other_rank_five
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I≤21)
    (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H=2)
    (k:Fin 3→K) (hk:k≠0) (Z:Finset I) (hZ:Z.card=8)
    (hSup:∀ a∈H,∀ i∉Z,T.gamma (Matrix.vecMulVec a k) i=0):
    Module.finrank K (activeV T Z)≤5:=by
  classical
  let E:=laneSection H k
  have hE:supported T Z E:=by
    rintro C ⟨a,ha,rfl⟩ i hi
    exact hSup a ha i hi
  let L:=supportUnion T Z E
  have hLsup:=supportUnion_supported Z E hE
  have hLZ:=supportUnion_subset T Z E
  have hL8:8≤L.card:=by
    apply common_row_plane_support_eight h (by simp) (exact_point_capacity3 h.reverse.rotate hi) (exact_weak_fullrow_four h hi) H hH k hk L
    intro a ha i hi
    exact hLsup _ ⟨a,ha,rfl⟩ i hi
  have hLcard:=Finset.card_le_card hLZ
  have hL':L=Z:=Finset.eq_of_subset_of_card_le hLZ (by omega)
  have hU:=col_mass_to_U h L E hLsup
  rw [laneSection_colAggregate _ _ hk,hH,Fintype.card_fin] at hU
  rw [hL'] at hU
  have hproper:∀ i∈L,(coeffForm T E i).ker≠⊤:=fun i hi he=>
    supportUnion_form_nonzero T Z E i hi (LinearMap.ker_eq_top.mp he)
  obtain ⟨C,hC⟩:=exists_avoid_finset L (fun i=>(coeffForm T E i).ker) hproper
  have hactive:activeSlice T C.val=L:=by
    ext i
    constructor
    · intro hi
      by_contra hn
      exact (Finset.mem_filter.mp hi).2 (hLsup C.val C.property i hn)
    · intro hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun he=>hC i hi (LinearMap.mem_ker.mpr he)⟩
  obtain ⟨a,ha,hCa⟩:=C.property
  have hCa':C.val=Matrix.vecMulVec a k:=hCa.symm
  have ha0:a≠0:=by
    intro he
    obtain ⟨i,hi⟩:L.Nonempty:=Finset.card_pos.mp (by omega)
    apply hC i hi
    apply LinearMap.mem_ker.mpr
    change T.gamma C.val i=0
    rw [hCa',he,Matrix.zero_vecMulVec,←MatrixTape.gammaLin_apply,map_zero]
    rfl
  have hsyl:=native_slice_sylvester h C.val
  rw [hactive,hL',hCa',outer_range_eq_point a k hk,finrank_span_singleton ha0,Fintype.card_fin,mul_one] at hsyl
  change Module.finrank K (activeU T Z)+Module.finrank K (activeV T Z)≤Z.card+3 at hsyl
  omega

theorem alpha_gamma_disjoint_zero_product
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (Z:Finset I) (A C:Matrix (Fin 3) (Fin 3) K)
    (hA:∀ i∉Z,T.alpha A i=0) (hC:∀ i∈Z,T.gamma C i=0):
    A*C=0:=by
  rw [←h.mul_cycleAC A C]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hI:i∈Z
  · rw [hC i hI,zero_mul,zero_smul]
  · rw [hA i hI,mul_zero,zero_smul]

#print axioms native_common_row_eight_other_rank_five
#print axioms alpha_gamma_disjoint_zero_product
end M3Atoms
