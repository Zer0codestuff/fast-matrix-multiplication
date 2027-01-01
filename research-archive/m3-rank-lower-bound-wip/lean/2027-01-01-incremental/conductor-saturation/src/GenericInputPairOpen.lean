import GenericPairRankExtension
import BinaryQuarticRelation
import TwoDimBank
import Mathlib.Algebra.MvPolynomial.Monad
/-! Simultaneous generic two-mask input witness: both masks full,
ratios separate distinct literal evaluated directions, and their
annihilator lies in any prescribed nonempty polynomial-open locus. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module MvPolynomial M3Conductor M3Native
variable {K I:Type*} [Field K] [Infinite K] [Fintype I]

noncomputable def pairMaskPoly (a:Fin 3→K) (right:Bool):MvPolynomial PairInputIndex K:=
  ∑ p:Fin 3,C (a p)*X (if right then Sum.inr p else Sum.inl p)

theorem pairMaskPoly_eval (a:Fin 3→K) (x:PairInputIndex→K) (b:Bool) :
    eval x (pairMaskPoly a b)=dotProduct (if b then secondInput x else firstInput x) a := by
  cases b <;> simp [pairMaskPoly,dotProduct,firstInput,secondInput,mul_comm]

theorem pairMaskPoly_nonzero (a:Fin 3→K) (ha:a≠0) (b:Bool) : pairMaskPoly a b≠0 := by
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord ha
  let e:Fin 3→K:=Pi.single j 1
  let x:=pairInput e e
  intro he
  have hh:=congrArg (eval x) he
  rw [pairMaskPoly_eval,map_zero] at hh
  cases b <;> change dotProduct e a=0 at hh <;> exact hj (by simpa [e,single_one_dotProduct] using hh)

noncomputable def pairRatioPoly (a b:Fin 3→K):MvPolynomial PairInputIndex K :=
  pairMaskPoly a true*pairMaskPoly b false-pairMaskPoly b true*pairMaskPoly a false

theorem pairRatioPoly_nonzero (a b:Fin 3→K) (h:LinearIndependent K (![a,b]:Fin 2→Fin 3→K)) : pairRatioPoly a b≠0 := by
  obtain ⟨u,v,hu0,hu1,hv0,hv1⟩:=M3Native.dual_pair a b h
  intro he
  have hh:=congrArg (eval (pairInput u v)) he
  simp only [pairRatioPoly,map_sub,map_mul,pairMaskPoly_eval,map_zero] at hh
  change dotProduct v a*dotProduct u b-dotProduct v b*dotProduct u a=0 at hh
  rw [hv0,hu1,hv1,hu0] at hh
  norm_num at hh

theorem mask_ratio_of_pair_poly_open (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (hne:∀ i,(T.U i).mulVec eta≠0) :
    ∃ p:MvPolynomial PairInputIndex K,p≠0 ∧ ∀ x,eval x p≠0→
      (∀ i,T.maskLin eta (firstInput x) i≠0)∧(∀ i,T.maskLin eta (secondInput x) i≠0)∧
      MaskRatioGeneric (T.maskSpace eta) (T.maskLin eta (firstInput x)) (T.maskLin eta (secondInput x)) := by
  classical
  let a:I→Fin 3→K:=fun i=>(T.U i).mulVec eta
  let J:={ij:I×I//LinearIndependent K (![a ij.1,a ij.2]:Fin 2→Fin 3→K)}
  obtain ⟨p,hp,hp'⟩:=MMRank.polynomial_open_finset (fun i:I×Bool=>pairMaskPoly (a i.1) i.2) (fun i=>pairMaskPoly_nonzero _ (hne i.1) _)
  obtain ⟨q,hq,hq'⟩:=MMRank.polynomial_open_finset (fun j:J=>pairRatioPoly (a j.val.1) (a j.val.2)) (fun j=>pairRatioPoly_nonzero _ _ j.property)
  refine ⟨p*q,mul_ne_zero hp hq,fun x hx=>?_⟩
  rw [map_mul] at hx
  have hM (i:I) (b:Bool): eval x (pairMaskPoly (a i) b)≠0:=hp' x (mul_ne_zero_iff.mp hx).1 (i,b)
  refine ⟨fun i=>?_,fun i=>?_,?_⟩
  · have hh:=hM i false
    rwa [pairMaskPoly_eval,←T.maskLin_dot] at hh
  · have hh:=hM i true
    rwa [pairMaskPoly_eval,←T.maskLin_dot] at hh
  · intro i j hij w hw
    obtain ⟨z,rfl⟩:=hw
    have hnot:¬LinearIndependent K (![a i,a j]:Fin 2→Fin 3→K):=by
      intro he
      have hh:=hq' x (mul_ne_zero_iff.mp hx).2 ⟨(i,j),he⟩
      apply hh
      simp only [pairRatioPoly,map_sub,map_mul,pairMaskPoly_eval]
      change dotProduct (secondInput x) (a i)*dotProduct (firstInput x) (a j)-dotProduct (secondInput x) (a j)*dotProduct (firstInput x) (a i)=0
      simp only [T.maskLin_dot] at hij
      exact sub_eq_zero.mpr hij
    rw [LinearIndependent.pair_iff' (hne i)] at hnot
    push_neg at hnot
    obtain ⟨c,hc⟩:=hnot
    change c•a i=a j at hc
    simp only [T.maskLin_dot]
    change dotProduct z (a i)*dotProduct (firstInput x) (a j)=dotProduct z (a j)*dotProduct (firstInput x) (a i)
    rw [←hc,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    ring

noncomputable def genericCrossPoly : Fin 3→MvPolynomial PairInputIndex K :=
  rowCross3 (fun p=>X (Sum.inl p)) (fun p=>X (Sum.inr p))

theorem genericCrossPoly_eval (x:PairInputIndex→K) (j:Fin 3) :
    eval x (genericCrossPoly j)=rowCross3 (firstInput x) (secondInput x) j := by
  fin_cases j <;> simp [genericCrossPoly,rowCross3,firstInput,secondInput]

theorem cross_open_from_open (p:MvPolynomial (Fin 3) K) (hp:p≠0) :
    ∃ q:MvPolynomial PairInputIndex K,q≠0 ∧ ∀ x,eval x q≠0→
      eval (rowCross3 (firstInput x) (secondInput x)) p≠0 ∧ rowCross3 (firstInput x) (secondInput x)≠0 := by
  let q:=bind₁ (genericCrossPoly (K:=K)) (p*X 0)
  have he (x:PairInputIndex→K):eval x q=eval (rowCross3 (firstInput x) (secondInput x)) p*rowCross3 (firstInput x) (secondInput x) 0:=by
    change eval x (bind₁ genericCrossPoly (p*X 0))=_
    rw [show eval x (bind₁ genericCrossPoly (p*X 0))=eval (fun j=>eval x (genericCrossPoly j)) (p*X 0) by
      exact MvPolynomial.eval₂Hom_bind₁ (RingHom.id K) x genericCrossPoly (p*X 0)]
    simp [genericCrossPoly_eval]
  have hq:q≠0:=by
    obtain ⟨a,ha⟩:∃ a:Fin 3→K,eval a (p*X 0)≠0:=by
      by_contra! hbad
      exact (mul_ne_zero hp (X_ne_zero 0)) (MvPolynomial.funext (by simpa using hbad))
    rw [map_mul,eval_X] at ha
    let u:Fin 3→K:=![-a 1,a 0,0]
    let v:Fin 3→K:=![-a 2/a 0,0,1]
    have hCross:rowCross3 u v=a:=by
      funext j
      fin_cases j <;> simp [rowCross3,u,v] <;> field_simp [(mul_ne_zero_iff.mp ha).2] <;> ring
    intro hz
    have hh:=he (pairInput u v)
    change eval (pairInput u v) q=eval (rowCross3 u v) p*rowCross3 u v 0 at hh
    rw [hz,map_zero,hCross] at hh
    exact ha hh.symm
  refine ⟨q,hq,fun x hx=>?_⟩
  rw [he] at hx
  exact ⟨(mul_ne_zero_iff.mp hx).1,fun hz=>(mul_ne_zero_iff.mp hx).2 (congrFun hz 0)⟩

theorem rowCross3_ann (u v:Fin 3→K) :
    dotProduct u (rowCross3 u v)=0 ∧ dotProduct v (rowCross3 u v)=0 := by
  constructor <;> simp [rowCross3,dotProduct,Fin.sum_univ_succ] <;> ring

theorem rowCross3_nonzero_duals (u v:Fin 3→K) (h:rowCross3 u v≠0) :
    (∃ x:Fin 3→K,dotProduct v x=1∧dotProduct u x=0) ∧
    (∃ x:Fin 3→K,dotProduct v x=0∧dotProduct u x=1) := by
  have hU:u≠0:=by intro hz;apply h;rw [hz];funext j;fin_cases j <;> simp [rowCross3]
  have hLI:LinearIndependent K (![u,v]:Fin 2→Fin 3→K):=(LinearIndependent.pair_iff' hU).mpr (fun c hc=>by
    apply h;rw [←hc];funext j;fin_cases j <;> simp [rowCross3,Pi.smul_apply,smul_eq_mul] <;> ring)
  obtain ⟨x,y,hx0,hx1,hy0,hy1⟩:=M3Native.dual_pair u v hLI
  exact ⟨⟨y,by rwa [dotProduct_comm],by rwa [dotProduct_comm]⟩,⟨x,by rwa [dotProduct_comm],by rwa [dotProduct_comm]⟩⟩

#print axioms mask_ratio_of_pair_poly_open
#print axioms cross_open_from_open
#print axioms rowCross3_nonzero_duals
end M3Foundation
