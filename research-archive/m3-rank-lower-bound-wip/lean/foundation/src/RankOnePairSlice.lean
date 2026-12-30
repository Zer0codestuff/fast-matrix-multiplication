import NativeSlice
/-! Exact saturation of a native width-two rank-one slice on two labels. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem outer_colAggregate_eq (a : P→K) (b : S→K) (hb : b≠0) :
    colAggregate (K ∙ Matrix.vecMulVec a b) = K ∙ a := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨C,hC,s,rfl⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hC
    refine Submodule.mem_span_singleton.mpr ⟨c*b s,?_⟩
    funext p
    change c*b s*a p=c*(a p*b s)
    ring
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    obtain ⟨s,hs⟩ := M3Pointcap.exists_nonzero_coord hb
    have h : (fun p => Matrix.vecMulVec a b p s)∈colAggregate (K ∙ Matrix.vecMulVec a b) :=
      Submodule.subset_span ⟨Matrix.vecMulVec a b,Submodule.subset_span (by simp),s,rfl⟩
    have hh := (colAggregate (K ∙ Matrix.vecMulVec a b)).smul_mem (b s)⁻¹ h
    convert hh using 1
    funext p
    change a p=(b s)⁻¹*(a p*b s)
    field_simp

theorem supported_span_single {T : MatrixTape K P Q S I} (C : Matrix P S K)
    (G : Finset I) (hG : ∀ i∉G,T.gamma C i=0) : supported T G (K ∙ C) := by
  intro C' hC' i hi
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hC'
  change T.gammaLin (c • C) i=0
  rw [map_smul]
  change c*T.gamma C i=0
  simp [hG i hi]

theorem rankOne_pair_slice_rows {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hq : Fintype.card Q=2) (a : P→K) (b : S→K) (ha : a≠0) (hb : b≠0)
    (G : Finset I) (hcard : G.card≤2)
    (hG : ∀ i∉G,T.gamma (Matrix.vecMulVec a b) i=0) :
    G.card=2 ∧ ∀ i∈G,∀ q, (fun s => T.V i q s)∈K ∙ b := by
  classical
  let T' := T.reverse.rotate
  let C' := Matrix.vecMulVec b a
  have hG' : ∀ i∉G,T'.gamma C' i=0 := by
    intro i hi
    have he : C'=(Matrix.vecMulVec a b).transpose := by
      ext s p; simp [C',Matrix.vecMulVec_apply,mul_comm]
    rw [he,show T'=T.reverse.rotate from rfl,transpose_gamma]
    exact hG i hi
  have hinc := columnBank_le_activeU h.reverse.rotate G (K ∙ C') (supported_span_single C' G hG')
  have hagg : colAggregate (K ∙ C')=K ∙ b := outer_colAggregate_eq b a ha
  have hdim := columnBank_finrank (Q := Q) (colAggregate (K ∙ C'))
  rw [hagg,finrank_span_singleton hb,hq,mul_one] at hdim
  have hdim' : Module.finrank K (columnBank (Q := Q) (colAggregate (K ∙ C')))=2 := by rw [hagg]; exact hdim
  have hbound := activeU_finrank_le T' G
  have hlo := Submodule.finrank_mono hinc
  change Module.finrank K (columnBank (Q := Q) (colAggregate (K ∙ C')))≤Module.finrank K (activeU T' G) at hlo
  change columnBank (Q := Q) (colAggregate (K ∙ C'))≤activeU T' G at hinc
  have hGc : G.card=2 := by omega
  have he := Submodule.eq_of_le_of_finrank_le hinc (by omega)
  refine ⟨hGc,fun i hi q => ?_⟩
  have hm := activeU_mem T' G i hi
  rw [← he] at hm
  have hh := hm q
  rw [show C'=Matrix.vecMulVec b a from rfl,outer_colAggregate_eq b a ha] at hh
  exact hh

#print axioms outer_colAggregate_eq
#print axioms rankOne_pair_slice_rows
end M3Native
