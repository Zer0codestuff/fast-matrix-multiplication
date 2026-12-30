import NormalSavingRebase
import NativeSixRectangular
import LiteralFiveCapacity
/-! Return restricted normalized labels to their literal original
length-21 positions. Capacities are applied only to the original full
tape or to one genuine exact held-pair replacement. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap M3PlaneFilter M3SharpPlane
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

abbrev residualLabels (L:Finset I):=↥(Finset.univ\L)

def residualEmbed (L:Finset I):residualLabels L↪I:=⟨Subtype.val,Subtype.val_injective⟩

theorem residual_map_disjoint (L:Finset I) (G:Finset (residualLabels L)):
    Disjoint L (G.map (residualEmbed L)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hj
  exact (Finset.mem_sdiff.mp j.property).2 hi

theorem residual_U_nonzero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I≤21) (L:Finset I) (c:residualLabels L→K) (hc:∀ i,c i≠0):
    ∀ i,((T.onFinset (Finset.univ\L)).rescaleU c).U i≠0 := by
  have hm:=h.isMinimal_of_card_eq21 (by have hh:=h.length_ge_twenty_one; omega)
  intro i
  change (c i)⁻¹ • T.U i.val≠0
  apply smul_ne_zero (inv_ne_zero (hc i))
  intro hz
  apply hm.no_zero_product i.val
  intro p q q' s s' p'
  rw [hz]; simp

theorem original_point_residual_capacity
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I≤21) (L:Finset I) (c:residualLabels L→K) (hc:∀ i,c i≠0)
    (a:Fin 3→K) (ha:a≠0) (G:Finset (residualLabels L))
    (hG:∀ i∈G,((T.onFinset (Finset.univ\L)).rescaleU c).U i∈normalColumnBank a) : G.card≤3:=by
  classical
  let J:=G.map (residualEmbed L)
  have hbank:∀ i∈J,T.U i∈normalColumnBank a:=by
    intro i hi
    obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hi
    have hh: (c j)⁻¹ • T.U j.val∈normalColumnBank a:=hG j hj
    have hm: c j • ((c j)⁻¹ • T.U j.val)∈normalColumnBank a:=Submodule.smul_mem _ _ hh
    rw [smul_smul,mul_inv_cancel₀ (hc j),one_smul] at hm
    exact hm
  have hp:=strong_point3 h hI a ha J (fun i hi q=>by
    obtain ⟨r,hr⟩:=hbank i hi
    exact ⟨r q,fun p=>by
      have he := (congrFun (congrFun hr p) q).symm
      change T.U i p q=a p*r q at he
      simpa [mul_comm] using he⟩)
  simpa [J] using hp

theorem original_plane_residual_capacity
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I≤21) (L:Finset I) (hL:6≤L.card)
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hN:Module.finrank K N=3)
    (hRect:∀ r:Fin 3→K,r≠0→N≠rowOnlyBank (P:=Fin 3) (K∙r))
    (hDel:∀ i∈L,T.V i∈N)
    (G:Finset (residualLabels L)) (R:Submodule K (Fin 3→K))
    (hR:Module.finrank K R≤2) (hNR:N≤rowOnlyBank (P:=Fin 3) R)
    (hG:∀ i∈G,T.V i.val∈rowOnlyBank (P:=Fin 3) R) :G.card≤2 := by
  classical
  have hR1:1≤Module.finrank K R:=by
    have hh:=Submodule.finrank_mono hNR
    rw [hN,rowOnlyBank_finrank,Fintype.card_fin] at hh
    omega
  have hR2:Module.finrank K R=2:=by
    by_contra hn
    have he:Module.finrank K R=1:=by omega
    have hrnot:R≠⊥:=by intro hz; rw [hz,finrank_bot] at he; omega
    obtain ⟨r,hr,hr0⟩:=R.ne_bot_iff.mp hrnot
    have hline:K∙r=R:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hr)
      (by rw [finrank_span_singleton hr0,he])
    have heq:N=rowOnlyBank (P:=Fin 3) R:=Submodule.eq_of_le_of_finrank_le hNR
      (by rw [hN,rowOnlyBank_finrank,Fintype.card_fin,he])
    exact hRect r hr0 (hline.symm ▸ heq)
  let J:=L∪G.map (residualEmbed L)
  have hJ:J.card=L.card+G.card:=by
    rw [Finset.card_union_of_disjoint (residual_map_disjoint L G),Finset.card_map]
  have hp:planeGroup T.reverse.rotate R J:=by
    intro i hi q
    have hh:T.V i∈rowOnlyBank (P:=Fin 3) R:=by
      rcases Finset.mem_union.mp hi with hi|hi
      · exact hNR (hDel i hi)
      · obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hi
        exact hG j hj
    exact hh q
  have h8:=sharp_plane8 h.reverse.rotate (by simp) (by simp) (by simp) hI R hR2 J hp
  omega

theorem original_fullrow_four_extra_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I≤21) (L:Finset I) (hL:6≤L.card)
    (r:Fin 3→K) (hr:r≠0) (M:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hRow:stationaryRowBank r≤M) (hM:Module.finrank K M≤4)
    (hDel:∀ i∈L,T.V i∈M) (j:residualLabels L) (hj:T.V j.val∈M) :False:=by
  classical
  have hbank:∀ i∈insert j.val L,T.V i∈M:=by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hj
    · exact hDel i hi
  have hh:=exact_weak_fullrow_four h hI r hr M hRow hM (insert j.val L) hbank
  rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp j.property).2] at hh
  omega

theorem original_five_bank_extra_capacity
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I≤21) (L:Finset I) (hL:6≤L.card)
    (M:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hM:Module.finrank K M≤5)
    (hDel:∀ i∈L,T.V i∈M) (G:Finset (residualLabels L))
    (hG:∀ i∈G,T.V i.val∈M) :G.card≤3:=by
  classical
  let J:=L∪G.map (residualEmbed L)
  have hJ:J.card=L.card+G.card:=by rw [Finset.card_union_of_disjoint (residual_map_disjoint L G),Finset.card_map]
  have hspan:labelSpan (K:=K) T.V J≤M:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases Finset.mem_union.mp i.property with hi|hi
    · exact hDel i.val hi
    · obtain ⟨j,hj,he⟩:=Finset.mem_map.mp hi
      change T.V i.val∈M
      rw [← he]
      exact hG j hj
  have h9:=literalFiveCapacity_W h.rotate.rotate (by simp) (by simp) (by simp) hI J ((Submodule.finrank_mono hspan).trans hM)
  omega

#print axioms original_point_residual_capacity
#print axioms original_plane_residual_capacity
#print axioms original_fullrow_four_extra_impossible
#print axioms original_five_bank_extra_capacity
end M3Foundation
