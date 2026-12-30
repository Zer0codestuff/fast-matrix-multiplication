import RowBankRankFive
import AtomGeometry
import NativeSlice
/-! Final native support-five obstruction shared by the two generalized
730 gauges: one held bank has rank≥4, the other rank≥5. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem native_rowbank_le_activeV730
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (a r:Fin 3→K) (ha:a≠0):
    rowOnlyBank (P:=Fin 3) (K∙r)≤activeV T (activeSlice T (Matrix.vecMulVec a r)):=by
  intro M hM
  have hh:=pointBank_le_activeU h.reverse.rotate r a ha (show M.transpose∈pointBank r from hM)
  rw [activeSlice_reverse_rotate_outer,activeU_reverse_rotate] at hh
  obtain ⟨N,hN,hEq⟩:=Submodule.mem_map.mp hh
  have he:N.transpose=M.transpose:=hEq
  exact (Matrix.transpose_injective he) ▸ hN

theorem native_rank_five_forbidden730
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (a r u v s t x:Fin 3→K)
    (ha:a≠0) (hr:r≠0) (hu:u≠0) (hv:v≠0)
    (hst:LinearIndependent K (![s,t]:Fin 2→Fin 3→K))
    (hx:x∉Submodule.span K (Set.range (![s,t]:Fin 2→Fin 3→K)))
    (G:Finset I) (hG:G=activeSlice T (Matrix.vecMulVec a r)) (h5:G.card≤5)
    (i j k j0:I) (hi:i∈G) (hj:j∈G) (hk:k∈G) (hj0:j0∈G)
    (hU:T.U i∉pointBank a)
    (hV1:T.V j=Matrix.vecMulVec u s)
    (hV2:T.V k=Matrix.vecMulVec u t)
    (hV3:T.V j0=Matrix.vecMulVec v x):False:=by
  classical
  have hu0:pointBank (Q:=Fin 3) a≤activeU T G:=by
    rw [hG];exact pointBank_le_activeU h a r hr
  have hUle:pointBank a⊔K∙T.U i≤activeU T G:=
    sup_le hu0 ((Submodule.span_singleton_le_iff_mem _ _).mpr (activeU_mem T G i hi))
  have hUdim:=Submodule.finrank_mono hUle
  rw [Submodule.finrank_sup_span_singleton hU,pointBank_finrank a ha,Fintype.card_fin] at hUdim
  have hv0:rowOnlyBank (P:=Fin 3) (K∙r)≤activeV T G:=by
    rw [hG];exact native_rowbank_le_activeV730 h a r ha
  have hv1:T.V j∈activeV T G:=Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
  have hv2:T.V k∈activeV T G:=Submodule.subset_span ⟨⟨k,hk⟩,rfl⟩
  have hv3:T.V j0∈activeV T G:=Submodule.subset_span ⟨⟨j0,hj0⟩,rfl⟩
  rw [hV1] at hv1;rw [hV2] at hv2;rw [hV3] at hv3
  have hVdim:=rowbank_plane_pair_cross_rank (activeV T G) r s t x u v hr hu hv
    (by simp) hst hx hv0 hv1 hv2 hv3
  have hSyl:=native_slice_sylvester h (Matrix.vecMulVec a r)
  dsimp only at hSyl
  rw [←hG,outer_range_eq_point a r hr,finrank_span_singleton ha,Fintype.card_fin,mul_one] at hSyl
  omega

#print axioms native_rowbank_le_activeV730
#print axioms native_rank_five_forbidden730
end M3Low223
