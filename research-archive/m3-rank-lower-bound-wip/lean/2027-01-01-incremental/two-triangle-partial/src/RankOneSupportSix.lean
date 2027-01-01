import CapacityIntegration
import AtomGraph

/-! No six-label rank-one native slice: each literal held five-or-six
dimensional span contains a full physical pointbank. Sharp fullpoint4
forces at least five in each bank; exact native Sylvester bound is 9,
a contradiction. This uses no ordinary arbitrary-four capacity. -/
open scoped Matrix BigOperators
namespace M3TwoTriangle
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem rankOne_rowBank_le_activeV
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (a r:Fin 3→K) (ha:a≠0):
    rowOnlyBank (P:=Fin 3) (K∙r)≤activeV T (activeSlice T (Matrix.vecMulVec a r)):=by
  classical
  intro M hM
  have ht:M.transpose∈pointBank r:=hM
  have hs:=pointBank_le_activeU h.reverse.rotate r a ha ht
  rw [activeSlice_reverse_rotate_outer,activeU_reverse_rotate] at hs
  obtain ⟨N,hN,he⟩:=Submodule.mem_map.mp hs
  have hNM:N=M:=Matrix.transpose_injective he
  exact hNM ▸ hN

theorem rankOne_six_mass_V
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I≤21) (a r:Fin 3→K) (ha:a≠0) (hr:r≠0)
    (hs:(activeSlice T (Matrix.vecMulVec a r)).card=6):
    5≤Module.finrank K (activeV T (activeSlice T (Matrix.vecMulVec a r))) :=by
  classical
  let G:=activeSlice T (Matrix.vecMulVec a r)
  by_contra hn
  change ¬5≤Module.finrank K (activeV T G) at hn
  have hd:Module.finrank K (activeV T G)≤4:=by omega
  have hh:=exact_fullrow_four_capacity h hI r hr (activeV T G)
    (rankOne_rowBank_le_activeV h a r ha) hd G
    (fun i hi=>Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
  change G.card≤5 at hh
  change G.card=6 at hs
  omega

theorem no_rankOne_support_six
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I≤21) (a r:Fin 3→K) (ha:a≠0) (hr:r≠0):
    (activeSlice T (Matrix.vecMulVec a r)).card≠6:=by
  classical
  intro hs
  have hv:=rankOne_six_mass_V h hI a r ha hr hs
  have hsr:(activeSlice T.reverse.rotate (Matrix.vecMulVec r a)).card=6:=by
    rwa [activeSlice_reverse_rotate_outer]
  have hu0:=rankOne_six_mass_V h.reverse.rotate hI r a hr ha hsr
  -- Apply transpose-rotation to the reversed tape once more, so the two
  -- held factor banks exchange and all physical ranks stay unchanged.
  let G:=activeSlice T (Matrix.vecMulVec a r)
  have he:activeV T.reverse.rotate G=
      (activeU T G).map (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap:=by
    unfold activeU activeV
    rw [Submodule.map_span]
    congr 1
    ext M
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨T.U i,⟨i,rfl⟩,rfl⟩
    · rintro ⟨M,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
  rw [activeSlice_reverse_rotate_outer,show activeSlice T (Matrix.vecMulVec a r)=G from rfl,he,
    ← (Submodule.equivMapOfInjective _
      (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).injective (activeU T G)).finrank_eq] at hu0
  have hsy:=native_slice_sylvester h (Matrix.vecMulVec a r)
  have hRank:Module.finrank K (Matrix.vecMulVec a r).mulVecLin.range=1:=by
    rw [outer_range_eq_point a r hr,finrank_span_singleton ha]
  change Module.finrank K (activeU T G)+Module.finrank K (activeV T G)≤
    G.card+Fintype.card (Fin 3)*Module.finrank K (Matrix.vecMulVec a r).mulVecLin.range at hsy
  rw [Fintype.card_fin,hRank] at hsy
  change 5≤Module.finrank K (activeV T G) at hv
  change G.card=6 at hs
  omega

#print axioms rankOne_rowBank_le_activeV
#print axioms rankOne_six_mass_V
#print axioms no_rankOne_support_six
end M3TwoTriangle
