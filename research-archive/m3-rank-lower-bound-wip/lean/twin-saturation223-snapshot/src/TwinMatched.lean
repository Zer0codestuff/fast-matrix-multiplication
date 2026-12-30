import TwinLinear
import TwinPlaneSplit

/-! Compare the two exact stationary splits of the common exterior.
Literal U evaluations, not a projected factor basis, determine the match. -/
open scoped Matrix BigOperators
namespace M3Twin
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem reverse_outer_slice (T:Tape) (q p:Fin 3→K) :
    activeSlice T.reverse (Matrix.vecMulVec p q)=activeSlice T.rotate (Matrix.vecMulVec q p) := by
  change activeSlice T.rotate.reverse.rotate _=_
  exact activeSlice_reverse_rotate_outer T.rotate q p

theorem reverse_wRow_mulVec (T:Tape) (q:Fin 3→K) (i:I):
    wRow T.reverse q i=(T.U i).mulVec q := by
  funext p
  simp [wRow,MatrixTape.reverse,Matrix.vecMul,Matrix.mulVec,dotProduct,mul_comm]

theorem alpha_outer_eval (T:Tape) (q p:Fin 3→K) (i:I):
    T.alpha (Matrix.vecMulVec q p) i=dotProduct p ((T.U i).mulVec q) := by
  classical
  simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate,Matrix.vecMulVec_apply,dotProduct,Matrix.mulVec]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem columnBank_annihilates_mulVec
    (w q:Fin 3→K) (U:Matrix (Fin 3) (Fin 3) K)
    (hU:U∈columnBank (dotLin w).ker):
    dotProduct w (U.mulVec q)=0 := by
  have he:U.mulVec q=∑ j,q j • (fun p=>U p j) := by
    funext p
    simp [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  have hmem : U.mulVec q∈(dotLin w).ker := by
    rw [he]
    exact Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (hU j))
  exact LinearMap.mem_ker.mp hmem

theorem common_nonzero_line
    (x u v:Fin 3→K) (hx:x≠0) (hxu:x∈K∙u) (hxv:x∈K∙v) :
    u∈K∙v := by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hxu
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp hxv
  have hc0:c≠0:=by intro he;apply hx;rw [←hc,he,zero_smul]
  refine Submodule.mem_span_singleton.mpr ⟨c⁻¹*d,?_⟩
  rw [←smul_smul,hd,←hc,smul_smul,inv_mul_cancel₀ hc0,one_smul]

theorem nonzero_line_trans
    (x y z u:Fin 3→K) (hx:x≠0) (hy:y≠0)
    (hxU:x∈K∙u) (hyU:y∈K∙u) (hxZ:x∈K∙z):
    y∈K∙z := by
  have hu:=common_nonzero_line x u z hx hxU hxZ
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr hu hyU

theorem transpose_projected_bank_rank
    (T:Tape) (q:Fin 3→K) (G:Finset I) :
    Module.finrank K (pointBank q⊔activeV T G:Submodule K (Matrix (Fin 3) (Fin 3) K))=
      Module.finrank K (rowOnlyBank (K∙q)⊔activeV T.reverse G:Submodule K (Matrix (Fin 3) (Fin 3) K)) := by
  let tr := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  have hp:(pointBank (Q:=Fin 3) q).map tr=rowOnlyBank (K∙q):=by
    ext M
    constructor
    · rintro ⟨N,hN,rfl⟩
      change N.transpose.transpose∈pointBank q
      simpa using hN
    · intro hM
      exact ⟨M.transpose,hM,by simp [tr]⟩
  have hv:(activeV T G).map tr=activeV T.reverse G:=by
    unfold activeV
    rw [Submodule.map_span]
    congr 1
    ext M
    constructor
    · rintro ⟨N,⟨j,rfl⟩,rfl⟩
      exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨T.V j,⟨j,rfl⟩,rfl⟩
  have he := (Submodule.equivMapOfInjective tr
    (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).injective
    (pointBank q⊔activeV T G : Submodule K (Matrix (Fin 3) (Fin 3) K))).finrank_eq
  rw [Submodule.map_sup,hp,hv] at he
  exact he

/-- Only one group need be identified with the reverse split. Its
five-dimensional projected V bound then follows by inclusion. -/
theorem twin_group_match
    (T:Tape) (a r q p:Fin 3→K) (IC IA:Finset I)
    (C:TwinPlaneSplit T a r IC) (A:TwinPlaneSplit T.reverse p q IA)
    (hpa:dotProduct p a≠0)
    (hSame:∀ i, (i∉IC∧i∉activeSlice T (Matrix.vecMulVec a r))↔
      (i∉IA∧i∉activeSlice T.rotate (Matrix.vecMulVec q p))) :
    ∃ u v:Fin 3→K,
      dotProduct p u=0 ∧ dotProduct p v=0 ∧
      dotProduct (C.normal 0) u=1 ∧ dotProduct (C.normal 1) u=0 ∧
      dotProduct (C.normal 0) v=0 ∧ dotProduct (C.normal 1) v=1 ∧
      Module.finrank K (pointBank q⊔activeV T (C.group 0) :
        Submodule K (Matrix (Fin 3) (Fin 3) K))≤5 := by
  classical
  obtain ⟨u,v,hpu,hpv,hw0u,hw1u,hw0v,hw1v⟩ :=
    dual_station_directions p a (C.normal 0) (C.normal 1) hpa
      (C.normalStationZero 0) (C.normalStationZero 1) (C.normalNonzero 1)
      (C.normalDistinct 0 1 (by decide))
  have hu:u≠0:=by intro h;rw [h,dotProduct_zero] at hw0u;exact zero_ne_one hw0u
  have extA (i:I) (hi:i∈C.group 0):i∈A.group 0∪A.group 1:=by
    apply (A.exterior i).mpr
    rw [reverse_outer_slice]
    exact (hSame i).mp ((C.exterior i).mp (Finset.mem_union_left _ hi))
  have hnon (i:I) (hi:i∈C.group 0):(T.U i).mulVec q≠0:=by
    rcases Finset.mem_union.mp (extA i hi) with hj|hj
    · exact (reverse_wRow_mulVec T q i) ▸ A.rowNonzero 0 i hj
    · exact (reverse_wRow_mulVec T q i) ▸ A.rowNonzero 1 i hj
  have hl (i:I) (hi:i∈C.group 0):(T.U i).mulVec q∈K∙u := by
    apply two_forms_common_line p (C.normal 1) a u hpa (C.normalStationZero 1)
      (C.normalNonzero 1) hu hpu hw1u
    · have hnotA:=((hSame i).mp ((C.exterior i).mp (Finset.mem_union_left _ hi))).2
      have hz:T.alpha (Matrix.vecMulVec q p) i=0:=by
        by_contra hn
        exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
      simpa [alpha_outer_eval] using hz
    · exact columnBank_annihilates_mulVec _ _ _ (C.companion 0 1 (by decide) i hi)
  obtain ⟨i,hi⟩:=Finset.card_pos.mp (by rw [C.groupCard 0];decide : 0<(C.group 0).card)
  have hext:=extA i hi
  have hchoose : ∃ g:Fin 2, i∈A.group g := by
    rcases Finset.mem_union.mp hext with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  obtain ⟨g,hg⟩:=hchoose
  have hiLine:(T.U i).mulVec q∈K∙A.normal g:=by
    rw [←reverse_wRow_mulVec]
    exact A.rowLine g i hg
  have hsub : C.group 0⊆A.group g := by
    intro j hj
    have hjline : (T.U j).mulVec q∈K∙A.normal g:=
      nonzero_line_trans _ _ _ _ (hnon i hi) (hnon j hj) (hl i hi) (hl j hj) hiLine
    have hchoose' : ∃ k:Fin 2,j∈A.group k := by
      rcases Finset.mem_union.mp (extA j hj) with h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    obtain ⟨k,hk⟩:=hchoose'
    have hkl:k=g:=by
      by_contra hne
      apply A.normalDistinct k g hne
      apply common_nonzero_line ((T.U j).mulVec q) _ _ (hnon j hj) _ hjline
      rw [←reverse_wRow_mulVec]
      exact A.rowLine k j hk
    simpa [hkl] using hk
  refine ⟨u,v,hpu,hpv,hw0u,hw1u,hw0v,hw1v,?_⟩
  rw [transpose_projected_bank_rank]
  have hle:activeV T.reverse (C.group 0)≤activeV T.reverse (A.group g):=by
    apply Submodule.span_le.mpr
    rintro M ⟨j,rfl⟩
    exact Submodule.subset_span ⟨⟨j,hsub j.property⟩,rfl⟩
  exact (Submodule.finrank_mono (sup_le_sup_left hle _)).trans (A.projectedFive g).le

#print axioms reverse_outer_slice
#print axioms reverse_wRow_mulVec
#print axioms alpha_outer_eval
#print axioms columnBank_annihilates_mulVec
#print axioms common_nonzero_line
#print axioms nonzero_line_trans
#print axioms transpose_projected_bank_rank
#print axioms twin_group_match
end M3Twin
