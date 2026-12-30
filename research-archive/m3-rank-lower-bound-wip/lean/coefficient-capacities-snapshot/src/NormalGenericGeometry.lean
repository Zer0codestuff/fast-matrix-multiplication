import NormalStationaryGuard
import NormalGeometry
/-! Simultaneous generic residual normalization with all full-column
support spaces, and avoidance of all normal column directions. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Native M3Conductor M3Pointcap
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem normal_singleton_generic_geometry
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N : Matrix (Fin 3) (Fin 3) K) (hN:N≠0)
    (h : T.RestrictedExact (normalTests (K∙N))) (hU:∀ i,T.U i≠0) :
    ∃ eta u₀ : Fin 3→K,∃ c:I→K,
      (∀ i,c i≠0) ∧ eta∉normalRankOneColumns (K∙N) ∧
      (T.rescaleU c).RestrictedExact (normalTests (K∙N)) ∧
      (∀ i,(T.rescaleU c).maskLin eta u₀ i=1) ∧
      (∀ u:Fin 3→K,u≠0→∀ B∈normalTests (K∙N),
        (∀ i,(T.rescaleU c).maskLin eta u i*(T.rescaleU c).beta B i=0)→B=0) ∧
      (∀ G : Finset I,∀ i∈G,((T.rescaleU c).U i).mulVec eta∈fullColumnsOf (activeU (T.rescaleU c) G)→
        ∀ x,((T.rescaleU c).U i).mulVec x∈fullColumnsOf (activeU (T.rescaleU c) G)) := by
  classical
  let Bad := {Gi : Finset I×I // ∃ x,(T.U Gi.2).mulVec x∉fullColumnsOf (activeU T Gi.1)}
  let H : Sum Unit Bad→Submodule K (Fin 3→K) := Sum.elim
    (fun _=>normalRankOneColumns (K∙N))
    (fun Gi=>(fullColumnsOf (activeU T Gi.val.1)).comap (T.U Gi.val.2).mulVecLin)
  have hH (j : Sum Unit Bad) : H j≠⊤ := by
    cases j with
    | inl j =>
      intro he
      have hh:=normalRankOneColumns_finrank (K∙N)
      rw [finrank_span_singleton hN] at hh
      change normalRankOneColumns (K∙N)=⊤ at he
      rw [he,finrank_top,Module.finrank_fintype_fun_eq_card] at hh
      simp at hh
    | inr j =>
      obtain ⟨x,hx⟩:=j.property
      intro he
      apply hx
      change x∈H (Sum.inr j)
      rw [he]
      exact Submodule.mem_top
  obtain ⟨eta,u₀,c,heta,_,hc,hR,h1,hzero⟩:=h.exists_normalized_mask hU H hH
  refine ⟨eta,u₀,c,hc,heta (Sum.inl ()),hR,h1,hzero,?_⟩
  let R:=T.rescaleU c
  have hspan (G:Finset I) : activeU R G=activeU T G := by
    exact weighted_span (fun i : ↥G=>T.U i) (fun i=>(c i)⁻¹) (fun i=>inv_ne_zero (hc i))
  have hgen : ∀ G : Finset I,∀ i,(T.U i).mulVec eta∈fullColumnsOf (activeU T G) →
      ∀ x,(T.U i).mulVec x∈fullColumnsOf (activeU T G) := by
    intro G i hi x
    by_contra hn
    let j:Bad:=⟨(G,i),x,hn⟩
    exact heta (Sum.inr j) hi
  intro G i hi hm x
  change (R.U i).mulVec x∈fullColumnsOf (activeU R G)
  rw [hspan G]
  have hm' : (T.U i).mulVec eta∈fullColumnsOf (activeU T G) := by
    change (R.U i).mulVec eta∈fullColumnsOf (activeU R G) at hm
    rw [hspan G] at hm
    have he: c i • (R.U i).mulVec eta=(T.U i).mulVec eta := by
      change c i • ((c i)⁻¹ • T.U i).mulVec eta=_
      rw [Matrix.smul_mulVec,smul_smul,mul_inv_cancel₀ (hc i),one_smul]
    rw [← he]
    exact (fullColumnsOf (activeU T G)).smul_mem _ hm
  have hmem:=hgen G i hm' x
  change ((c i)⁻¹ • T.U i).mulVec x∈fullColumnsOf (activeU T G)
  rw [Matrix.smul_mulVec]
  exact (fullColumnsOf (activeU T G)).smul_mem _ hmem

#print axioms normal_singleton_generic_geometry
end M3Foundation
