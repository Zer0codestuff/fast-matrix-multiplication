import HinvMappedGroupCounts
import HinvAbstractResponseGroups

/-! Invertible short Hankel branch of the genuinely moving
zero-station d3/e5 chart. The effective pair compression,
rank-two response geometry and common-row exception are all
derived from the literal tape. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem mapped_hinv_frame_nonsingular
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (D:HinvMappedFrame T S.S)
    (h:T.BrentExact)
    (hB:LinearIndependent (SourceClosure K) D.b):
    ∃y:Fin 4→SourceClosure K,(chartResponseFrame D.chart D.b y).det≠0 := by
  let L:=SourceClosure K
  let e:=sourceClosureEmbedding K
  let T':=extendedSymbolicTape T
  let eta:=extendedSymbolicSource K
  by_contra hn
  push Not at hn
  obtain ⟨v,hv,hLine⟩:=frame_identically_singular_common_output D.chart D.b hB hn
  let p:=fun a b=>e (D.probe a b)
  let C0:MatThree L:=(S.S.C 0).map e
  have hC0:C0≠0:=by
    intro hz
    apply S.S.hCI.ne_zero 0
    ext p q
    exact e.injective (by simpa [C0] using congrFun (congrFun hz p) q)
  have hGamma(i:I):T'.gamma C0 i=e (S.S.w i):=by
    change ((symbolicTape T).map e).gamma ((S.S.C 0).map e) i=e (S.S.w i)
    rw [gamma_map,S.S.hC]
    change e (S.S.w i*(S.S.t (S.S.g i))^(0:Nat))=_
    simp
  have hS(i:I)(hi:e (S.S.w i)≠0):e (S.sigma i)≠0:=
    (map_ne_zero e).mpr (S.hsigma i ((map_ne_zero e).mp hi))
  have hA(i:I)(hi:e (S.S.w i)≠0):(T'.U i).mulVec eta=e (S.sigma i) • extendedNode S.S (S.S.g i):=
    extendedNode_U_eval S i ((map_ne_zero e).mp hi)
  have hline(i:I)(hi:e (S.S.w i)≠0)(y:Fin 4→L):
      coordinateResponseLin (chartResponseColumn T' eta D.chart p i) y∈L∙v:=by
    apply hLine
    rw [D.hFrame]
    exact Submodule.subset_span ⟨i,rfl⟩
  exact chart_response_common_output_impossible T' ((symbolicTape_exact h).map e) eta C0 hC0
    D.chart p (vector_family_scalar_independent e D.probe D.hProbe) S.S.g (fun i=>e (S.S.w i))
    (fun i=>e (S.sigma i)) (extendedNode S.S) hGamma hS hA (extendedNode_eval_surjective D) v hv hline

set_option pp.fullNames true
#print axioms mapped_hinv_frame_nonsingular
end M3Integration
