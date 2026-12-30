import TwinMatched
import LiteralThreeCapacityTerminal

/-! Native double contraction inserts the shared actual V point into
the five-term group span. The sixth distinct literal label enforces
the sharp four-dimensional lower bound. -/
open scoped Matrix BigOperators
namespace M3Twin
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem pointBank_annihilator_alpha (T:Tape) (a q w:Fin 3→K) {i:I}
    (h:T.U i∈pointBank a) (hw:dotProduct w a=0) :
    T.alpha (Matrix.vecMulVec q w) i=0 := by
  rw [alpha_outer_eval]
  apply columnBank_annihilates_mulVec
  intro j
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (h j)
  rw [←hc]
  exact Submodule.smul_mem _ _ (LinearMap.mem_ker.mpr hw)

theorem shared_dyad_in_group
    {T:Tape} (h:T.BrentExact) (a r q:Fin 3→K)
    (ha:a≠0) (hr:r≠0)
    (hC3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (IC:Finset I) (hIC:∀ i∈IC,wRow T r i=0)
    (C:TwinPlaneSplit T a r IC) (u:Fin 3→K)
    (hw0u:dotProduct (C.normal 0) u=1)
    (hw1u:dotProduct (C.normal 1) u=0):
    Matrix.vecMulVec q r∈activeV T (C.group 0) := by
  classical
  let A:=Matrix.vecMulVec q (C.normal 0)
  let D:=Matrix.vecMulVec u r
  have hnative: A*D=Matrix.vecMulVec q r:=by
    simp [A,D,Matrix.vecMulVec_mul_vecMulVec,hw0u]
  rw [←hnative,←h.mul_cycleAC A D]
  apply Submodule.sum_mem
  intro i hi
  by_cases hg:i∈C.group 0
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hg⟩,rfl⟩)
  · have hz: T.alpha A i=0∨T.gamma D i=0:=by
      by_cases hI:i∈IC
      · exact Or.inr (by simp [D,gamma_outer_wRow,hIC i hI])
      · by_cases hL:i∈activeSlice T (Matrix.vecMulVec a r)
        · left
          have hU:T.U i∈pointBank a:=by
            rw [←rankOne_support3_bank h a r ha hr (by simp) hC3]
            exact activeU_mem T _ i hL
          exact pointBank_annihilator_alpha T a q (C.normal 0) hU (C.normalStationZero 0)
        · right
          have hiUnion: i∈C.group 0∪C.group 1:=(C.exterior i).mpr ⟨hI,hL⟩
          have hi1:= (Finset.mem_union.mp hiUnion).resolve_left hg
          obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (C.rowLine 1 i hi1)
          change T.gamma (Matrix.vecMulVec u r) i=0
          rw [gamma_outer_wRow,←hc,smul_dotProduct,hw1u,smul_zero]
    rcases hz with hz|hz
    · change (T.gamma D i*T.alpha A i) • T.V i∈_
      simp [hz]
    · change (T.gamma D i*T.alpha A i) • T.V i∈_
      simp [hz]

theorem shared_label_in_group
    {T:Tape} (h:T.BrentExact) (a r q p:Fin 3→K)
    (ha:a≠0) (hr:r≠0) (hq:q≠0) (hp:p≠0)
    (hC3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (hA3:(activeSlice T.rotate (Matrix.vecMulVec q p)).card=3)
    (i:I) (hiC:i∈activeSlice T (Matrix.vecMulVec a r))
    (hiA:i∈activeSlice T.rotate (Matrix.vecMulVec q p))
    (G:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hG:Matrix.vecMulVec q r∈G) : T.V i∈G := by
  have hVcol:T.V i∈pointBank q:=by
    rw [←rankOne_support3_bank h.rotate q p hq hp (by simp) hA3]
    exact activeU_mem T.rotate _ i hiA
  have hVrow := rankOne_support3_transpose_bank h a r ha hr (by simp) hC3 i hiC
  exact ((Submodule.span_singleton_le_iff_mem _ _).mpr hG)
    (in_two_pointBanks q r hq (T.V i) hVcol hVrow)

theorem twin_literal_span_four
    {T:Tape} (h:T.BrentExact) (hI:Fintype.card I≤21) (a r q p:Fin 3→K)
    (ha:a≠0) (hr:r≠0) (hq:q≠0) (hp:p≠0)
    (hC3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (hA3:(activeSlice T.rotate (Matrix.vecMulVec q p)).card=3)
    (IC:Finset I) (C:TwinPlaneSplit T a r IC)
    (i:I) (hiC:i∈activeSlice T (Matrix.vecMulVec a r))
    (hiA:i∈activeSlice T.rotate (Matrix.vecMulVec q p))
    (hG:Matrix.vecMulVec q r∈activeV T (C.group 0)) :
    4≤Module.finrank K (activeV T (C.group 0)) := by
  classical
  have hnot:i∉C.group 0:=fun hi=>((C.exterior i).mp (Finset.mem_union_left _ hi)).2 hiC
  have hV:=shared_label_in_group h a r q p ha hr hq hp hC3 hA3 i hiC hiA _ hG
  let L:=insert i (C.group 0)
  have hc:L.card=6:=by rw [show L=insert i (C.group 0) from rfl,Finset.card_insert_of_notMem hnot,C.groupCard 0]
  have hle:labelSpan (K:=K) T.V L≤activeV T (C.group 0):=by
    apply Submodule.span_le.mpr
    rintro M ⟨j,rfl⟩
    rcases Finset.mem_insert.mp j.property with hj|hj
    · simpa [hj] using hV
    · exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
  by_contra! hsmall
  have hrank:Module.finrank K (labelSpan (K:=K) T.V L)≤3 :=
    (Submodule.finrank_mono hle).trans (by omega)
  have := literalThreeCapacity_V h hI L hrank
  omega

#print axioms pointBank_annihilator_alpha
#print axioms shared_dyad_in_group
#print axioms shared_label_in_group
#print axioms twin_literal_span_four
end M3Twin
