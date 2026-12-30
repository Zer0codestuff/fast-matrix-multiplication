import CHigh222Proof12
import CHigh222Proof13
import CHigh222Proof15

/-! Canonical source body: HighTranspose -/

/-! Physical transpose transport for the literal bank spans, rank,
directness, independence and old pointbank containments. -/
open scoped Matrix BigOperators
namespace M3High222
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem transpose_labelSpan (v:I→(Matrix (Fin 3) (Fin 3) K)) (G:Finset I):
    labelSpan (K:=K) (fun i=> (v i).transpose) G=
      (labelSpan (K:=K) v G).map (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap:=by
  unfold labelSpan
  rw [Submodule.map_span]
  congr 1
  ext M;constructor
  · rintro ⟨i,rfl⟩;exact ⟨v i,⟨i,rfl⟩,rfl⟩
  · rintro ⟨M,⟨i,rfl⟩,rfl⟩;exact ⟨i,rfl⟩

theorem transpose_labelSpan_rank (v:I→(Matrix (Fin 3) (Fin 3) K)) (G:Finset I):
    Module.finrank K (labelSpan (K:=K) (fun i=>(v i).transpose) G)=Module.finrank K (labelSpan (K:=K) v G):=by
  rw [transpose_labelSpan,←(Submodule.equivMapOfInjective _
    (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).injective (labelSpan (K:=K) v G)).finrank_eq]

theorem disjoint_of_transpose_spans (v:I→(Matrix (Fin 3) (Fin 3) K)) (G H:Finset I)
    (hd:Disjoint (labelSpan (K:=K) (fun i=>(v i).transpose) G) (labelSpan (K:=K) (fun i=>(v i).transpose) H)):
    Disjoint (labelSpan (K:=K) v G) (labelSpan (K:=K) v H):=by
  apply Submodule.disjoint_def.mpr
  intro M hG hH
  have htG:M.transpose∈labelSpan (K:=K) (fun i=>(v i).transpose) G:=by
    rw [transpose_labelSpan];exact ⟨M,hG,rfl⟩
  have htH:M.transpose∈labelSpan (K:=K) (fun i=>(v i).transpose) H:=by
    rw [transpose_labelSpan];exact ⟨M,hH,rfl⟩
  exact Matrix.transpose_injective (by simpa using Submodule.disjoint_def.mp hd _ htG htH)

theorem independent_of_transpose_spans (v:I→(Matrix (Fin 3) (Fin 3) K)) (G:Finset I)
    (hl:LinearIndependent K (fun i:{i // i∈G}=>(v i).transpose)):
    LinearIndependent K (fun i:{i // i∈G}=>v i):=
  LinearIndependent.of_comp (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap hl

theorem colbank_of_transpose_rowbank (v:I→(Matrix (Fin 3) (Fin 3) K)) (G:Finset I) (a:(Fin 3 → K))
    (h:rowOnlyBank (P:=Fin 3) (K∙a)≤labelSpan (K:=K) (fun i=>(v i).transpose) G):
    pointBank (Q:=Fin 3) a≤labelSpan (K:=K) v G:=by
  intro M hM
  have ht:M.transpose∈labelSpan (K:=K) (fun i=>(v i).transpose) G:=h hM
  rw [transpose_labelSpan] at ht
  obtain ⟨N,hN,he⟩:=ht
  have hn:N=M:=Matrix.transpose_injective he
  exact hn ▸ hN

theorem rowplane_of_transpose_colplane (v:I→(Matrix (Fin 3) (Fin 3) K)) (G:Finset I) (R:Submodule K (Fin 3 → K))
    (h:∀i∈G,(v i).transpose∈columnBank R):labelSpan (K:=K) v G≤rowOnlyBank R:=by
  apply Submodule.span_le.mpr
  rintro M ⟨i,rfl⟩
  exact h i i.property

theorem colplane_span (v:I→(Matrix (Fin 3) (Fin 3) K)) (G:Finset I) (R:Submodule K (Fin 3 → K))
    (h:∀i∈G,v i∈columnBank R):labelSpan (K:=K) v G≤columnBank R:=by
  apply Submodule.span_le.mpr
  rintro M ⟨i,rfl⟩;exact h i i.property

theorem transpose_rightCol (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (a:(Fin 3 → K)) (i:I):
    wRow T.reverse.rotate a i=(T.W i).mulVec a:=by
  funext j
  simp [wRow,MatrixTape.reverse,MatrixTape.rotate,Matrix.vecMul,Matrix.mulVec,dotProduct,mul_comm]

#print axioms transpose_labelSpan
#print axioms disjoint_of_transpose_spans
#print axioms independent_of_transpose_spans
#print axioms colbank_of_transpose_rowbank
#print axioms transpose_rightCol
end M3High222
