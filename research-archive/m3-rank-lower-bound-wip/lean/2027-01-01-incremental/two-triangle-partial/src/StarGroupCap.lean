import TriangleSupportSets
import StarGroupColumnAnn
import TriangleSymmetryBase
import RankOneSupportSix

/-! Full-rank incoming product and fixed star-mask line force at
most six labels in the group. The seventh would fill the physical
column plane after adding the actual old B0 tester; the other three
residual factors and old solo8 would occupy a single row pointbank.
All tests are normalized literally, not merely by dimension. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "TPlus" => M3Foundation.TwoTriangle.plusStar

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

theorem starGroupSection_disjoint_ker (J:Finset (Fin 10)):
    Disjoint (D.starGroupSection J) D.R.betaLin.ker:=by
  apply disjoint_iff.mpr
  apply bot_unique
  intro M hm
  obtain ⟨x,hx,rfl⟩:=hm.1
  change x.val=0
  exact D.normalV.normalized_zero _ x.property (LinearMap.mem_ker.mp hm.2)

theorem normalB_residual_zero (j:Fin 2):D.R.betaLin (normalB j)=0:=
  beta_residual_zero (D.C.extend D.R) D.R (fun B i=>rfl) (normalB j) (Bidx j) (D.B_support j)

theorem normalB0_in_groupColPlane (θ:Fin 2→K): (normalB 0:Mat3 K)∈columnBank (Q:=Fin 3) (groupColPlane θ):=by
  rw [show (normalB 0:Mat3 K)=normalA 1 from rfl,normalA1_matrix]
  intro j
  change (fun i=>(!![0,0,0;0,1,0;0,0,0]:Mat3 K) i j)∈groupColPlane θ
  have he:(fun i=>(!![0,0,0;0,1,0;0,0,0]:Mat3 K) i j)=basisE (K:=K) 1 j • (![0,1,0]:Vec3 K):=by
    funext i;fin_cases i <;>fin_cases j <;>simp [basisE,Pi.smul_apply,smul_eq_mul]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [groupColPlane]))

noncomputable def starGroupPlusOld0 (J:Finset (Fin 10)):Submodule K (Mat3 K):=
  D.starGroupSection J⊔K∙(normalB 0:Mat3 K)

theorem starGroupPlusOld0_dim (J:Finset (Fin 10)):
    Module.finrank K (D.starGroupPlusOld0 J)=Module.finrank K (D.starGroupSection J)+1:=by
  have hline:K∙(normalB 0:Mat3 K)≤D.R.betaLin.ker:=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr (D.normalB_residual_zero 0))
  have hd:=Disjoint.mono_right hline (D.starGroupSection_disjoint_ker J)
  have he:=Submodule.finrank_sup_add_finrank_inf_eq (D.starGroupSection J) (K∙(normalB 0:Mat3 K))
  rw [disjoint_iff.mp hd,finrank_bot,add_zero,finrank_span_singleton (normalB_ne 0)] at he
  exact he

theorem starGroupPlusOld0_in_plane (J:Finset (Fin 10)) (θ:Fin 2→K)
    (h:∀i∈J,maskEval TPlus (D.R.W i)∈K∙θ):
    D.starGroupPlusOld0 J≤columnBank (Q:=Fin 3) (groupColPlane θ):=
  sup_le (D.starGroupSection_in_plane J θ h) ((Submodule.span_singleton_le_iff_mem _ _).mpr (normalB0_in_groupColPlane θ))

theorem starGroupPlusOld0_unknown_zero (J:Finset (Fin 10)) (i:Fin 10) (hi:i∉J) (M:Mat3 K)
    (hM:M∈D.starGroupPlusOld0 J):D.R.beta M i=0:=by
  let f:Mat3 K→ₗ[K]K:=(LinearMap.proj i).comp D.R.betaLin
  have hle:D.starGroupPlusOld0 J≤f.ker:=by
    apply sup_le
    · intro M hm
      exact LinearMap.mem_ker.mpr ((D.starGroupSection_coeff_zero J M hm).1 i hi)
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      apply LinearMap.mem_ker.mpr
      exact congrFun (D.normalB_residual_zero 0) i
  exact LinearMap.mem_ker.mp (hle hM)

theorem starGroupPlusOld0_solo8_zero (J:Finset (Fin 10)) (M:Mat3 K)
    (hM:M∈D.starGroupPlusOld0 J): (D.C.extend D.R).beta M (Sum.inl 8)=0:=by
  let f:=betaAt (D.C.extend D.R) (Sum.inl 8)
  have hle:D.starGroupPlusOld0 J≤f.ker:=by
    apply sup_le
    · intro M hm
      exact LinearMap.mem_ker.mpr (D.starGroupSection_coeff_zero J M hm).2.2
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      apply LinearMap.mem_ker.mpr
      exact beta_at_zero_of_notmem (D.C.extend D.R) (normalB 0) (Bidx 0) (D.B_support 0) 8 (by decide)
  exact LinearMap.mem_ker.mp (hle hM)

theorem starGroup_cap6 (h3:Module.finrank K D.codeVf=3) (J:Finset (Fin 10)) (θ:Fin 2→K)
    (hθ:θ≠0) (h:∀i∈J,maskEval TPlus (D.R.W i)∈K∙θ):J.card≤6:=by
  classical
  let E:=D.starGroupPlusOld0 J
  let H:=groupColPlane θ
  have hdim:=D.starGroupSection_dim h3 J θ h
  have hE:=D.starGroupPlusOld0_dim J
  change Module.finrank K E=Module.finrank K (D.starGroupSection J)+1 at hE
  have hle:E≤columnBank (Q:=Fin 3) H:=D.starGroupPlusOld0_in_plane J θ h
  have hH:Module.finrank K H=2:=groupColPlane_rank θ hθ
  have hbank:Module.finrank K (columnBank (Q:=Fin 3) H)=6:=by rw [columnBank_finrank,Fintype.card_fin,hH]
  have hup:=Submodule.finrank_mono hle
  rw [hbank] at hup
  by_contra hn
  have hJ7:J.card=7:=by omega
  have he:E=columnBank (Q:=Fin 3) H:=by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [hbank]
    omega
  let G:=oldKnownSet {8} (Finset.univ\J)
  have hcard:G.card=4:=by
    rw [show G=oldKnownSet {8} (Finset.univ\J) from rfl,oldKnownSet,Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_image_of_injective _ Sum.inr_injective,
        Finset.card_singleton,Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,Fintype.card_fin,hJ7] <;> decide
    · apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hi
      obtain ⟨q,hq,hEq⟩:=Finset.mem_image.mp hj
      contradiction
  have hrow:∀i∈G,(D.C.extend D.R).V i∈rowOnlyBank (P:=Fin 3) (K∙groupColNormal θ):=by
    intro i hi
    apply groupColPlane_trace_ann θ hθ
    intro B hB
    have hb:B∈E:=he.symm ▸ hB
    change (D.C.extend D.R).beta B i=0
    rcases i with i|i
    · have h8:i=8:=by simpa using (oldKnownSet_inl_iff _ _ _).mp hi
      subst i
      exact D.starGroupPlusOld0_solo8_zero J B hb
    · exact D.starGroupPlusOld0_unknown_zero J i (Finset.mem_sdiff.mp ((oldKnownSet_inr_iff _ _ _).mp hi)).2 B hb
  have hp:∀i∈G,(D.C.extend D.R).reverse.rotate.U i∈pointBank (Q:=Fin 3) (groupColNormal θ):=hrow
  have hcap:=exact_point_capacity3 D.exact.reverse.rotate (by decide) (groupColNormal θ) (groupColNormal_ne θ hθ) G hp
  omega

end ExactTriangleChart
#print axioms ExactTriangleChart.starGroupPlusOld0_dim
#print axioms ExactTriangleChart.starGroup_cap6
end M3TwoTriangle
