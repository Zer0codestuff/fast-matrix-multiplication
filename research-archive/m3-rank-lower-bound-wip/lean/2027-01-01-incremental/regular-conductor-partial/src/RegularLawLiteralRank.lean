import RegularLawAxesOpen
import RegularLiteralPairRank
import PartialNativeBounds
/-! Native rank cost of a six-dimensional literal bank; row-pair
rank is computed by transposing the fixed two-probe matrix. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem literalSixCapacity_W
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I≤21) (H:Finset I)
    (hH:Module.finrank K (labelSpan (K:=K) T.W H)≤6):H.card≤12:=by
  classical
  let N:=labelSpan (K:=K) T.W H
  let E:=N.dualAnnihilator.comap
    (traceLinearMap : Matrix (Fin 3) (Fin 3) K→ₗ[K]Module.Dual K (Matrix (Fin 3) (Fin 3) K))
  have hemap:E.map traceLinearMap=N.dualAnnihilator:=by
    apply Submodule.map_comap_eq_self
    rw [LinearMap.range_eq_top.mpr traceLinearMap_surjective];exact le_top
  have hedim:=(Submodule.equivMapOfInjective traceLinearMap
    (show Function.Injective (traceLinearMap : Matrix (Fin 3) (Fin 3) K→ₗ[K]Module.Dual K (Matrix (Fin 3) (Fin 3) K)) from tracePairLin_injective) E).finrank_eq
  rw [hemap] at hedim
  have hdim:=Subspace.finrank_add_finrank_dualAnnihilator_eq N
  simp only [Module.finrank_matrix,Module.finrank_self,mul_one,Fintype.card_fin] at hdim
  have hE3:3≤Module.finrank K E:=by change Module.finrank K N≤6 at hH;omega
  obtain ⟨v,hv⟩:=exists_linearIndependent_of_le_finrank (R:=K) (M:=E) (n:=3) hE3
  let E0:=(Submodule.span K (Set.range v)).map E.subtype
  have hE0:Module.finrank K E0=3:=by rw [←(Submodule.equivMapOfInjective E.subtype Subtype.val_injective _).finrank_eq,finrank_span_eq_card hv,Fintype.card_fin]
  have hE0E:E0≤E:=by rintro C ⟨x,hx,rfl⟩;exact x.property
  let G:=Finset.univ\H
  have hG:supported T G E0:=by
    intro C hC i hnot
    have hmem:i∈H:=by simpa [G] using hnot
    have hh:T.W i∈N:=Submodule.subset_span ⟨⟨i,hmem⟩,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mp (hE0E hC) _ hh
  have h9:=native_three_partial (by simp) (by simp) G E0 (nativeThirdExact_of_exact h E0) hG hE0
  rw [Fintype.card_fin] at h9
  have hGc:G.card=Fintype.card I-H.card:=by rw [show G=Finset.univ\H from rfl,Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ H),Finset.card_univ]
  omega

theorem literalSixCapacity_U
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I≤21) (H:Finset I)
    (hH:Module.finrank K (labelSpan (K:=K) T.U H)≤6):H.card≤12:=literalSixCapacity_W h.rotate hi H hH

def rowPairMap (k r:Fin 3→K):Matrix (Fin 3) (Fin 3) K→ₗ[K]((Fin 3⊕Fin 3)→K) where
  toFun U:=Sum.elim (Matrix.vecMul k U) (Matrix.vecMul r U)
  map_add' U V:=by funext j;cases j <;> simp [Matrix.vecMul_add,Pi.add_apply]
  map_smul' t U:=by funext j;cases j <;> simp [Matrix.vecMul_smul,Pi.smul_apply]

def retainedRowPairMatrix (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (H:Finset I) (k r:Fin 3→K):
    Matrix I (Fin 3⊕Fin 3) K:=Matrix.of fun i j=>if i∈H then rowPairMap k r (T.U i) j else 0

theorem retainedRowPairMatrix_mulVec (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (H:Finset I) (k r:Fin 3→K)
    (x:(Fin 3⊕Fin 3)→K): (retainedRowPairMatrix T H k r).mulVec x=
      retainedRowProbe T H k (fun j=>x (Sum.inl j))+retainedRowProbe T H r (fun j=>x (Sum.inr j)):=by
  funext i
  by_cases hi:i∈H
  · change (∑ j,(if i∈H then rowPairMap k r (T.U i) j else 0)*x j)=_
    simp only [if_pos hi,Fintype.sum_sum_type,rowPairMap,LinearMap.coe_mk,AddHom.coe_mk,Sum.elim_inl,Sum.elim_inr,Pi.add_apply,retainedRowProbe]
    rw [Matrix.dotProduct_mulVec,Matrix.dotProduct_mulVec]
    rfl
  · simp [retainedRowPairMatrix,retainedRowProbe,hi,Matrix.mulVec,dotProduct,Pi.add_apply]

theorem rowPairMap_literal_rank_le
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (H:Finset I) (k r:Fin 3→K)
    (hrank:Module.finrank K ↥((retainedRowProbe T H k).range⊔(retainedRowProbe T H r).range)≤3):
    Module.finrank K ((labelSpan (K:=K) T.U H).map (rowPairMap k r))≤3:=by
  let M:=retainedRowPairMatrix T H k r
  have hle:M.mulVecLin.range≤(retainedRowProbe T H k).range⊔(retainedRowProbe T H r).range:=by
    rintro _ ⟨x,rfl⟩
    change M.mulVec x∈_
    rw [retainedRowPairMatrix_mulVec]
    exact Submodule.mem_sup.mpr ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩
  have hM:Module.finrank K M.mulVecLin.range≤3:=(Submodule.finrank_mono hle).trans hrank
  have hRow:Module.finrank K (Submodule.span K (Set.range M.row))≤3:=by
    rw [Matrix.finrank_span_range_row,←Matrix.finrank_range_mulVecLin]
    exact hM
  apply (Submodule.finrank_mono ?_).trans hRow
  rw [labelSpan,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  apply Submodule.subset_span
  refine ⟨i.val,?_⟩
  funext j
  change (if i.val∈H then rowPairMap k r (T.U i.val) j else 0)=_
  rw [if_pos i.property]

#print axioms literalSixCapacity_U
#print axioms rowPairMap_literal_rank_le
end M3Atoms
