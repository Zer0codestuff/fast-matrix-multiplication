import InactiveNormalBank
import ConicSplitRowRank
import NativeNormalResponse

/-! The active response word space is a subspace of the exact
fifteen-row annihilator, hence has dimension at most n−15.
The native sandwich maps every such word back into the inactive
normal bank. No full response-rank assumption is used. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

def activeResponseWord (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (G:Finset I) (a:I→Fin 3→K) (X:MatThree K) (p:Fin 3) : {i // i∈G}→K :=
  fun i=>(T.V i.val).mulVec (X.mulVec (a i.val)) p

def activeResponseSpace (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (G:Finset I) (a:I→Fin 3→K) (L:Submodule K (MatThree K)) :
    Submodule K ({i // i∈G}→K) :=
  Submodule.span K (Set.range fun j:L×Fin 3=>activeResponseWord T G a j.1.val j.2)

theorem physical_normal_trace_zero (E:Submodule K (MatThree K))
    (X:MatThree K) (hX:X∈transposeE (frobNormalBank E))
    (C:MatThree K) (hC:C∈E) : tracePairLin C X=0 := by
  obtain ⟨N,hN,hXe⟩:=hX
  have he: frobToDual N C=0:=(mem_frobNormalBank_iff _ _).mp hN C hC
  change N.transpose=X at hXe
  rw [←hXe]
  rw [frobToDual_apply] at he
  simp only [tracePairLin,Matrix.transpose_apply]
  simpa [mul_comm] using he

theorem activeResponseWord_split_relation
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (E:Submodule K (MatThree K)) (G:Finset I) (hG:supported T G E)
    (a b:I→Fin 3→K) (g:I→Fin n) (w:I→K) (t:Fin n→K)
    (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (C:Fin 5→MatThree K) (hC:∀ k,T.gamma (C k)=conicWord g w t k)
    (hCm:∀ k,C k∈E)
    (X:MatThree K) (hX:X∈transposeE (frobNormalBank E)) (p:Fin 3) :
    activeResponseWord T G a X p∈(conicSplitRowMatrix G g w t b).transpose.mulVecLin.ker := by
  apply LinearMap.mem_ker.mpr
  funext x
  have h:=native_response_sum T hT (C x.1) X
  rw [physical_normal_trace_zero E X hX (C x.1) (hCm x.1),zero_smul] at h
  rw [←Finset.sum_subset (Finset.subset_univ G) (fun i _ hi=>by rw [hG _ (hCm x.1) i hi,zero_smul])] at h
  have hh:=congrFun (congrFun h p) x.2
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at hh
  have he:(∑ i∈G,T.gamma (C x.1) i*(T.V i*X*T.U i) p x.2)=
      ∑ i∈G,w i*t (g i)^x.1.val*b i x.2*((T.V i).mulVec (X.mulVec (a i)) p) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hC,hU i hi,Matrix.mul_assoc,Matrix.mul_vecMulVec,Matrix.mul_vecMulVec]
    simp [conicWord,Matrix.vecMulVec_apply]
    ring
  rw [he] at hh
  change (∑ i:{i // i∈G},w i.val*t (g i.val)^x.1.val*b i.val x.2*
      ((T.V i.val).mulVec (X.mulVec (a i.val)) p))=0
  exact (Finset.sum_subtype G (fun _=>Iff.rfl) (fun i:I=>w i*t (g i)^x.1.val*b i x.2*
    ((T.V i).mulVec (X.mulVec (a i)) p))).symm.trans hh

theorem activeResponseSpace_dimension
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (E:Submodule K (MatThree K)) (G:Finset I) (hG:supported T G E)
    (a b:I→Fin 3→K) (g:I→Fin n) (w:I→K) (t:Fin n→K)
    (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (C:Fin 5→MatThree K) (hC:∀ k,T.gamma (C k)=conicWord g w t k)
    (hCm:∀ k,C k∈E) (hCI:LinearIndependent K C) :
    Module.finrank K (activeResponseSpace T G a (transposeE (frobNormalBank E)))+15≤G.card := by
  have hle:activeResponseSpace T G a (transposeE (frobNormalBank E))≤
      (conicSplitRowMatrix G g w t b).transpose.mulVecLin.ker := by
    apply Submodule.span_le.mpr
    rintro z ⟨⟨X,p⟩,rfl⟩
    exact activeResponseWord_split_relation T hT E G hG a b g w t hU C hC hCm X.val X.property p
  have h:=Submodule.finrank_mono hle
  have hdim:=conic_split_relation_kernel_dim T hT E G hG a g w t b hU C hC hCm hCI
  omega

def activeResponseSandwichMap
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I)
    (b:I→Fin 3→K) (q:Fin 3) : ({i // i∈G}→K)→ₗ[K]MatThree K :=
  bankMap (fun i=>b i.val q • T.W i.val)

theorem activeResponseSandwich_mem_normal
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (G:Finset I) (a b:I→Fin 3→K) (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (L:Submodule K (MatThree K)) (hW:∀ i∉G,T.W i∈L) (q:Fin 3) :
    activeResponseSpace T G a L≤L.comap (activeResponseSandwichMap T G b q) := by
  apply Submodule.span_le.mpr
  rintro z ⟨⟨X,p⟩,rfl⟩
  let f:I→MatThree K:=fun i=>(T.V i*X.val*T.U i) p q • T.W i
  have h:=native_sandwich T hT X.val q p
  change (∑ i,f i)=if q=p then X.val else 0 at h
  have hsum:∑ i∈G,f i∈L := by
    have hh:=Finset.sum_sdiff (Finset.subset_univ G) (f:=f)
    have hcomp:∑ i∈Finset.univ\G,f i∈L:=L.sum_mem (fun i hi=>L.smul_mem _ (hW i (Finset.mem_sdiff.mp hi).2))
    have hfull:∑ i,f i∈L:=by rw [h];split <;> simp [X.property]
    have he:∑ i∈G,f i=(∑ i,f i)-(∑ i∈Finset.univ\G,f i):=by
      rw [←hh];abel
    rw [he];exact L.sub_mem hfull hcomp
  change activeResponseSandwichMap T G b q (activeResponseWord T G a X.val p)∈L
  have he:activeResponseSandwichMap T G b q (activeResponseWord T G a X.val p)=∑ i∈G,f i:=by
    change (∑ i:{i // i∈G},((T.V i.val).mulVec (X.val.mulVec (a i.val)) p) • (b i.val q • T.W i.val))=_
    rw [←Finset.sum_subtype G (fun _=>Iff.rfl) (fun i:I=>((T.V i).mulVec (X.val.mulVec (a i)) p) • (b i q • T.W i))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show f i=(T.V i*X.val*T.U i) p q • T.W i from rfl,hU i hi,Matrix.mul_assoc,
      Matrix.mul_vecMulVec,Matrix.mul_vecMulVec,Matrix.vecMulVec_apply,smul_smul]
  rw [he]
  exact hsum

set_option pp.fullNames true
#print axioms physical_normal_trace_zero
#print axioms activeResponseWord_split_relation
#print axioms activeResponseSpace_dimension
#print axioms activeResponseSandwich_mem_normal
end M3Integration
