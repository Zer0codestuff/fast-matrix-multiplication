import ActiveResponseSpace

/-! Native active response rank bound for any all-low E5 support.
The coefficient basis is arbitrary, so an actual station and a cubic
complement need not be embedded into a fictitious quartic code. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def nativeSplitRowMatrix (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (G:Finset I) (C:Fin 5→MatThree K) (b:I→Fin 3→K) :
    Matrix {i // i∈G} (Fin 5×Fin 3) K:=fun i k=>T.gamma (C k.1) i.val*b i.val k.2

theorem native_split_rowMatrix_injective
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (E:Submodule K (MatThree K)) (G:Finset I) (hG:supported T G E)
    (a b:I→Fin 3→K)
    (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (C:Fin 5→MatThree K)
    (hCm:∀ k,C k∈E) (hCI:LinearIndependent K C) :
    Function.Injective (nativeSplitRowMatrix T G C b).mulVecLin := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have hz:∀ i:{i // i∈G},∑ k:Fin 5×Fin 3,T.gamma (C k.1) i.val*b i.val k.2*x k=0 := by
    intro i
    exact congrFun (LinearMap.mem_ker.mp hx) i
  have hsum(q:Fin 3):∑ k:Fin 5,x (k,q) • C k=0 := by
    ext p s
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
    calc
      (∑ k:Fin 5,x (k,q)*C k p s)=
          ∑ k:Fin 5,∑ r:Fin 3,x (k,r)*(if q=r then C k p s else 0) := by simp [mul_ite]
      _=∑ k:Fin 5,∑ r:Fin 3,x (k,r)*∑ i∈G,
          (T.gamma (C k) i*b i r)*(a i p*T.V i q s) := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro r _
        have h:=literal_low_native_cell T hT E G hG a b hU (C k) (hCm k) p q r s
        exact congrArg (x (k,r)*·) h.symm
      _=∑ k:Fin 5,∑ r:Fin 3,∑ i∈G,x (k,r)*((T.gamma (C k) i*b i r)*(a i p*T.V i q s)) := by
        simp_rw [Finset.mul_sum]
      _=∑ k:Fin 5,∑ i∈G,∑ r:Fin 3,x (k,r)*((T.gamma (C k) i*b i r)*(a i p*T.V i q s)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
      _=∑ i∈G,∑ k:Fin 5,∑ r:Fin 3,x (k,r)*((T.gamma (C k) i*b i r)*(a i p*T.V i q s)) := Finset.sum_comm
      _=∑ i∈G,(∑ k:Fin 5×Fin 3,T.gamma (C k.1) i*b i k.2*x k)*(a i p*T.V i q s) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Fintype.sum_prod_type,Finset.sum_mul]
        simp_rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro r _
        ring
      _=0:=by
        apply Finset.sum_eq_zero
        intro i hi
        rw [show (∑ k:Fin 5×Fin 3,T.gamma (C k.1) i*b i k.2*x k)=0 from hz ⟨i,hi⟩,zero_mul]
  funext k
  exact Fintype.linearIndependent_iff.mp hCI (fun p=>x (p,k.2)) (hsum k.2) k.1

theorem native_split_relation_kernel_dim
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (E:Submodule K (MatThree K)) (G:Finset I) (hG:supported T G E)
    (a b:I→Fin 3→K)
    (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (C:Fin 5→MatThree K)
    (hCm:∀ k,C k∈E) (hCI:LinearIndependent K C) :
    Module.finrank K (nativeSplitRowMatrix T G C b).transpose.mulVecLin.ker+15=G.card := by
  let R:=nativeSplitRowMatrix T G C b
  have hinj:=native_split_rowMatrix_injective T hT E G hG a b hU C hCm hCI
  have hRank0:=LinearMap.finrank_range_of_inj hinj
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hRank0
  have h:=R.transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,Matrix.rank_transpose,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at h
  change R.rank=15 at hRank0
  change R.rank+Module.finrank K (nativeSplitRowMatrix T G C b).transpose.mulVecLin.ker=G.card at h
  omega

theorem native_activeResponseWord_split_relation
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (E:Submodule K (MatThree K)) (G:Finset I) (hG:supported T G E)
    (a b:I→Fin 3→K)
    (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (C:Fin 5→MatThree K)
    (hCm:∀ k,C k∈E)
    (X:MatThree K) (hX:X∈transposeE (frobNormalBank E)) (p:Fin 3) :
    activeResponseWord T G a X p∈(nativeSplitRowMatrix T G C b).transpose.mulVecLin.ker := by
  apply LinearMap.mem_ker.mpr
  funext x
  have h:=native_response_sum T hT (C x.1) X
  rw [physical_normal_trace_zero E X hX (C x.1) (hCm x.1),zero_smul] at h
  rw [←Finset.sum_subset (Finset.subset_univ G) (fun i _ hi=>by rw [hG _ (hCm x.1) i hi,zero_smul])] at h
  have hh:=congrFun (congrFun h p) x.2
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at hh
  have he:(∑ i∈G,T.gamma (C x.1) i*(T.V i*X*T.U i) p x.2)=
      ∑ i∈G,T.gamma (C x.1) i*b i x.2*((T.V i).mulVec (X.mulVec (a i)) p) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hU i hi,Matrix.mul_assoc,Matrix.mul_vecMulVec,Matrix.mul_vecMulVec]
    simp [Matrix.vecMulVec_apply]
    ring
  rw [he] at hh
  change (∑ i:{i // i∈G},T.gamma (C x.1) i.val*b i.val x.2*
      ((T.V i.val).mulVec (X.mulVec (a i.val)) p))=0
  exact (Finset.sum_subtype G (fun _=>Iff.rfl) (fun i:I=>T.gamma (C x.1) i*b i x.2*
    ((T.V i).mulVec (X.mulVec (a i)) p))).symm.trans hh

theorem native_activeResponseSpace_dimension
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (E:Submodule K (MatThree K)) (G:Finset I) (hG:supported T G E)
    (a b:I→Fin 3→K)
    (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (C:Fin 5→MatThree K)
    (hCm:∀ k,C k∈E) (hCI:LinearIndependent K C) :
    Module.finrank K (activeResponseSpace T G a (transposeE (frobNormalBank E)))+15≤G.card := by
  have hle:activeResponseSpace T G a (transposeE (frobNormalBank E))≤
      (nativeSplitRowMatrix T G C b).transpose.mulVecLin.ker := by
    apply Submodule.span_le.mpr
    rintro z ⟨⟨X,p⟩,rfl⟩
    exact native_activeResponseWord_split_relation T hT E G hG a b hU C hCm X.val X.property p
  have h:=Submodule.finrank_mono hle
  have hdim:=native_split_relation_kernel_dim T hT E G hG a b hU C hCm hCI
  omega


set_option pp.fullNames true
#print axioms native_split_rowMatrix_injective
#print axioms native_split_relation_kernel_dim
#print axioms native_activeResponseWord_split_relation
#print axioms native_activeResponseSpace_dimension
end M3Integration
