import NativeConicMomentGauge
import RestrictedSplitDefectOne

/-! Native 15 independent coefficient rows on the all-low affine
conic support, regardless of the literal second factors. Also gives
exact row relations for a common projected split-column defect. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

def conicSplitRowMatrix (G:Finset I) (g:I→Fin n) (w:I→K) (t:Fin n→K) (b:I→Fin 3→K) :
    Matrix {i // i∈G} (Fin 5×Fin 3) K := fun i k=>w i.val*t (g i.val)^k.1.val*b i.val k.2

theorem literal_low_native_cell
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (E:Submodule K (MatThree K)) (G:Finset I) (hG:supported T G E)
    (a b:I→Fin 3→K) (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (C:MatThree K) (hC:C∈E) (p q r s:Fin 3) :
    ∑ i∈G,(T.gamma C i*b i r)*(a i p*T.V i q s)=if q=r then C p s else 0 := by
  classical
  have h:=hT.slice C p r q s
  rw [←Finset.sum_subset (Finset.subset_univ G) (fun i _ hi=>by rw [hG C hC i hi,zero_mul,zero_mul])] at h
  have hh:(∑ i∈G,T.gamma C i*T.U i p r*T.V i q s)=if q=r then C p s else 0 := by
    by_cases hr:q=r
    · simpa [hr] using h
    · simpa [hr,Ne.symm hr] using h
  rw [←hh]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hU i hi]
  simp [Matrix.vecMulVec_apply]
  ring

theorem conic_split_rowMatrix_injective
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (E:Submodule K (MatThree K)) (G:Finset I) (hG:supported T G E)
    (a:I→Fin 3→K) (g:I→Fin n) (w:I→K) (t:Fin n→K) (b:I→Fin 3→K)
    (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (C:Fin 5→MatThree K) (hC:∀ k,T.gamma (C k)=conicWord g w t k)
    (hCm:∀ k,C k∈E) (hCI:LinearIndependent K C) :
    Function.Injective (conicSplitRowMatrix G g w t b).mulVecLin := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have hz:∀ i:{i // i∈G},∑ k:Fin 5×Fin 3,w i.val*t (g i.val)^k.1.val*b i.val k.2*x k=0 := by
    intro i
    exact congrFun (LinearMap.mem_ker.mp hx) i
  have hsum(q:Fin 3):∑ k:Fin 5,x (k,q) • C k=0 := by
    ext p s
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
    calc
      (∑ k:Fin 5,x (k,q)*C k p s)=
          ∑ k:Fin 5,∑ r:Fin 3,x (k,r)*(if q=r then C k p s else 0) := by simp [mul_ite]
      _=∑ k:Fin 5,∑ r:Fin 3,x (k,r)*∑ i∈G,
          (w i*t (g i)^k.val*b i r)*(a i p*T.V i q s) := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro r _
        have h:=literal_low_native_cell T hT E G hG a b hU (C k) (hCm k) p q r s
        rw [hC] at h
        exact congrArg (x (k,r)*·) (by simpa [conicWord] using h.symm)
      _=∑ k:Fin 5,∑ r:Fin 3,∑ i∈G,x (k,r)*((w i*t (g i)^k.val*b i r)*(a i p*T.V i q s)) := by
        simp_rw [Finset.mul_sum]
      _=∑ k:Fin 5,∑ i∈G,∑ r:Fin 3,x (k,r)*((w i*t (g i)^k.val*b i r)*(a i p*T.V i q s)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
      _=∑ i∈G,∑ k:Fin 5,∑ r:Fin 3,x (k,r)*((w i*t (g i)^k.val*b i r)*(a i p*T.V i q s)) := Finset.sum_comm
      _=∑ i∈G,(∑ k:Fin 5×Fin 3,w i*t (g i)^k.1.val*b i k.2*x k)*(a i p*T.V i q s) := by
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
        rw [show (∑ k:Fin 5×Fin 3,w i*t (g i)^k.1.val*b i k.2*x k)=0 from hz ⟨i,hi⟩,zero_mul]
  funext k
  exact Fintype.linearIndependent_iff.mp hCI (fun p=>x (p,k.2)) (hsum k.2) k.1

theorem conic_split_relation_kernel_dim
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (E:Submodule K (MatThree K)) (G:Finset I) (hG:supported T G E)
    (a:I→Fin 3→K) (g:I→Fin n) (w:I→K) (t:Fin n→K) (b:I→Fin 3→K)
    (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (C:Fin 5→MatThree K) (hC:∀ k,T.gamma (C k)=conicWord g w t k)
    (hCm:∀ k,C k∈E) (hCI:LinearIndependent K C) :
    Module.finrank K (conicSplitRowMatrix G g w t b).transpose.mulVecLin.ker+15=G.card := by
  let R:=conicSplitRowMatrix G g w t b
  have hinj:=conic_split_rowMatrix_injective T hT E G hG a g w t b hU C hC hCm hCI
  have hRank0:=LinearMap.finrank_range_of_inj hinj
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hRank0
  have h:=R.transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,Matrix.rank_transpose,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at h
  change R.rank=15 at hRank0
  change R.rank+Module.finrank K (conicSplitRowMatrix G g w t b).transpose.mulVecLin.ker=G.card at h
  omega

theorem conic_common_defect_in_relation_kernel
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (E:Submodule K (MatThree K)) (G:Finset I) (hG:supported T G E)
    (a:I→Fin 3→K) (g:I→Fin n) (w:I→K) (t:Fin n→K) (b:I→Fin 3→K)
    (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (C:Fin 5→MatThree K) (hC:∀ k,T.gamma (C k)=conicWord g w t k)
    (hCm:∀ k,C k∈E) (j:I) (hj:j∈G) (k:I→K)
    (q0:Fin 3) (hbad:Matrix.vecMulVec (a j) (fun s=>T.V j q0 s)∉E)
    (hProj:∀ i∈G,∀ q:Fin 3,Matrix.vecMulVec (a i) (fun s=>T.V i q s)-
      k i • Matrix.vecMulVec (a j) (fun s=>T.V j q s)∈E) :
    (fun i:{i // i∈G}=>k i.val)∈(conicSplitRowMatrix G g w t b).transpose.mulVecLin.ker ∧ k j≠0 := by
  classical
  let H:Submodule K (Fin 3×Fin 3×Fin 3→K):=(restrictedSplitLift (Q:=Fin 3) E).range
  let Q:=H.mkQ
  let Z:=splitLowColumn T a j
  have hZ:Q Z≠0 := by
    intro h
    apply hbad
    have hh:Z∈H.mkQ.ker:=h
    rw [Submodule.ker_mkQ] at hh
    exact restrictedSplitLift_fibre_mem E Z hh q0
  have hq(i:I)(hi:i∈G):Q (splitLowColumn T a i)=k i • Q Z := by
    let F:Fin 3→E:=fun q=>⟨Matrix.vecMulVec (a i) (fun s=>T.V i q s)-
      k i • Matrix.vecMulVec (a j) (fun s=>T.V j q s),hProj i hi q⟩
    have he:splitLowColumn T a i-k i • Z∈H := ⟨F,rfl⟩
    have hh:splitLowColumn T a i-k i • Z∈H.mkQ.ker:=by rw [Submodule.ker_mkQ];exact he
    simpa [Q,map_sub,map_smul,sub_eq_zero] using LinearMap.mem_ker.mp hh
  have hkj:k j≠0 := by
    intro hz
    have hh:=hq j hj
    exact hZ (by simpa [Z,hz] using hh)
  refine ⟨?_ ,hkj⟩
  apply LinearMap.mem_ker.mpr
  funext x
  let F:Fin 3→E:=fun q=>if q=x.2 then ⟨C x.1,hCm x.1⟩ else 0
  have hF:(restrictedSplitLift (Q:=Fin 3) E) F∈H:=⟨F,rfl⟩
  have he:(restrictedSplitLift (Q:=Fin 3) E) F=
      ∑ i∈G,(w i*t (g i)^x.1.val*b i x.2) • splitLowColumn T a i := by
    funext y
    have hh:=literal_low_native_cell T hT E G hG a b hU (C x.1) (hCm x.1) y.1 y.2.1 x.2 y.2.2
    rw [hC] at hh
    change (F y.2.1).val y.1 y.2.2=_
    simp only [F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,splitLowColumn,conicWord]
    by_cases h:y.2.1=x.2 <;> simpa [h,conicWord] using hh.symm
  have h0:Q ((restrictedSplitLift (Q:=Fin 3) E) F)=0:=by
    change (restrictedSplitLift (Q:=Fin 3) E) F∈H.mkQ.ker
    rw [Submodule.ker_mkQ]
    exact hF
  rw [he,map_sum] at h0
  have hh:(∑ i∈G,Q ((w i*t (g i)^x.1.val*b i x.2) • splitLowColumn T a i))=
      ∑ i∈G,(w i*t (g i)^x.1.val*b i x.2*k i) • Q Z := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul,hq i hi,smul_smul]
  rw [hh,←Finset.sum_smul] at h0
  have hz:∑ i∈G,w i*t (g i)^x.1.val*b i x.2*k i=0:=(smul_eq_zero.mp h0).resolve_right hZ
  change (∑ i:{i // i∈G},w i.val*t (g i.val)^x.1.val*b i.val x.2*k i.val)=0
  exact (Finset.sum_subtype G (fun _=>Iff.rfl) (fun i:I=>w i*t (g i)^x.1.val*b i x.2*k i)).symm.trans hz

set_option pp.fullNames true
#print axioms literal_low_native_cell
#print axioms conic_split_rowMatrix_injective
#print axioms conic_split_relation_kernel_dim
#print axioms conic_common_defect_in_relation_kernel
end M3Integration
