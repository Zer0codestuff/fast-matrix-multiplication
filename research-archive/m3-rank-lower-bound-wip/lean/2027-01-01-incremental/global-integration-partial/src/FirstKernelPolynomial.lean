import SecondKernelEquiv
import IvanovConductorBridge

/-! First-conductor polynomial kernel and native product bank. Both
dimensions are generic ranks of literal polynomial matrices, with
no extraneous algebraic-closure choices. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor MvPolynomial Module
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

def firstKernelPoly (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) :
    (I×Fin 3)→ResponseUnknown I→MvPolynomial (Fin 3) K
  | (i,p),Sum.inl j=>if i=j then -physicalMaskPolynomial T i p else 0
  | (i,p),Sum.inr (k,s,q)=>if p=k then C (T.W i q s) else 0

theorem firstKernelPoly_eval
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (x:ResponseUnknown I→K) (i:I) (p:Fin 3) :
    (specializedMatrix (firstKernelPoly T) eta).mulVec x (i,p)=
      T.gamma (secondBank x p) i - (T.U i).mulVec eta p*secondWord x i := by
  classical
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
  have hleft:(∑ j:I,specializedMatrix (firstKernelPoly T) eta (i,p) (Sum.inl j)*x (Sum.inl j))=
      -((T.U i).mulVec eta p*secondWord x i) := by
    simp [specializedMatrix,specializedColumns,firstKernelPoly,physicalMaskPolynomial_eval,secondWord,apply_ite,ite_mul]
  have hright:(∑ y:Fin 3×Fin 3×Fin 3,specializedMatrix (firstKernelPoly T) eta (i,p) (Sum.inr y)*x (Sum.inr y))=
      T.gamma (secondBank x p) i := by
    simp [specializedMatrix,specializedColumns,firstKernelPoly,Fintype.sum_prod_type,apply_ite,ite_mul,
      MatrixTape.gamma,secondBank,mul_comm]
  rw [hleft,hright,neg_add_eq_sub]
  rfl

theorem firstKernelPoly_eval_iff
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (x:ResponseUnknown I→K) :
    x∈(specializedMatrix (firstKernelPoly T) eta).mulVecLin.ker ↔
      ∀ p i,T.gamma (secondBank x p) i=(T.U i).mulVec eta p*secondWord x i := by
  constructor
  · intro hx p i
    have hh:=congrFun (LinearMap.mem_ker.mp hx) (i,p)
    change (specializedMatrix (firstKernelPoly T) eta).mulVec x (i,p)=0 at hh
    rw [firstKernelPoly_eval] at hh
    exact sub_eq_zero.mp hh
  · intro hx
    apply LinearMap.mem_ker.mpr
    funext a
    change (specializedMatrix (firstKernelPoly T) eta).mulVec x a=0
    rw [firstKernelPoly_eval,hx,sub_self]

theorem firstWord_of_polynomial_kernel
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (x:ResponseUnknown I→K) (hx:x∈(specializedMatrix (firstKernelPoly T) eta).mulVecLin.ker) :
    secondWord x∈T.conductorD eta := by
  have hb:=(firstKernelPoly_eval_iff T eta x).mp hx
  intro m hm
  obtain ⟨u,rfl⟩:=hm
  let B:MatThree K:=∑ p:Fin 3,u p • secondBank x p
  refine ⟨B,?_⟩
  funext i
  change T.gamma B i=T.maskLin eta u i*secondWord x i
  rw [T.maskLin_dot]
  change T.gammaLin (∑ p:Fin 3,u p • secondBank x p) i=dotProduct u ((T.U i).mulVec eta)*secondWord x i
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    MatrixTape.gammaLin_apply,hb,dotProduct,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  ring

def firstKernelWordEquiv
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K) :
    (specializedMatrix (firstKernelPoly T) eta).mulVecLin.ker≃ₗ[K]T.conductorD eta := by
  let A:=(specializedMatrix (firstKernelPoly T) eta).mulVecLin.ker
  let f:A→ₗ[K]T.conductorD eta:=
    { toFun := fun x=>⟨secondWord x.val,firstWord_of_polynomial_kernel T eta x.val x.property⟩
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y he
    have hword:secondWord x.val=secondWord y.val:=congrArg Subtype.val he
    have hx:=(firstKernelPoly_eval_iff T eta x.val).mp x.property
    have hy:=(firstKernelPoly_eval_iff T eta y.val).mp y.property
    have hrep(p:Fin 3):secondBank x.val p=secondBank y.val p:=by
      apply h.gammaLin_injective
      funext i
      rw [MatrixTape.gammaLin_apply,MatrixTape.gammaLin_apply,hx,hy,hword]
    apply Subtype.ext
    funext i
    cases i with
    | inl i=>exact congrFun hword i
    | inr j=>exact congrFun (congrFun (hrep j.1) j.2.1) j.2.2
  · intro z
    obtain ⟨R,hR⟩:=T.exists_conductor_rep eta z.val z.property
    let x:ResponseUnknown I→K:=Sum.elim z.val (fun a=>R (Pi.single a.1 1) a.2.1 a.2.2)
    have hword:secondWord x=z.val:=rfl
    have hrep(p:Fin 3):secondBank x p=R (Pi.single p 1):=rfl
    have hker:x∈A:=by
      apply (firstKernelPoly_eval_iff T eta x).mpr
      intro p i
      rw [hrep,hword,hR,T.maskLin_dot,single_dotProduct,one_mul]
    exact ⟨⟨x,hker⟩,Subtype.ext hword⟩

theorem first_conductor_dimension_open
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) :
    ∃ (r:Nat) (q:Fin r→ResponseUnknown I→MvPolynomial (Fin 3) K)
      (p:MvPolynomial (Fin 3) K),p≠0 ∧
      (∀ k i,∑ j,firstKernelPoly T i j*q k j=0) ∧
      ∀ eta:Fin 3→K,MvPolynomial.eval eta p≠0→
        Module.finrank K (T.conductorD eta)=r∧
        Submodule.span K (Set.range fun k:Fin r=>secondWord (fun j=>MvPolynomial.eval eta (q k j)))=
          T.conductorD eta := by
  obtain ⟨q,p,hp,hnull,hopen⟩:=polynomial_kernel_open (firstKernelPoly T)
  let r:=Module.finrank (PolyFraction (Fin 3) K) (symbolicMatrix (firstKernelPoly T)).mulVecLin.ker
  refine ⟨r,q,p,hp,hnull,?_⟩
  intro eta hη
  obtain ⟨hLI,hspan⟩:=hopen eta hη
  have hdim:=finrank_span_eq_card hLI
  rw [Fintype.card_fin,hspan,(firstKernelWordEquiv h eta).finrank_eq] at hdim
  refine ⟨hdim,?_⟩
  let H:Submodule K (ResponseUnknown I→K):=(specializedMatrix (firstKernelPoly T) eta).mulVecLin.ker
  let f:=secondWordLin (K:=K) (I:=I)
  have he:H.map f=T.conductorD eta := by
    apply le_antisymm
    · rintro w ⟨x,hx,rfl⟩
      exact firstWord_of_polynomial_kernel T eta x hx
    · intro w hw
      obtain ⟨x,hx⟩:=(firstKernelWordEquiv h eta).surjective ⟨w,hw⟩
      exact ⟨x.val,x.property,congrArg Subtype.val hx⟩
  rw [←he]
  change _=((specializedMatrix (firstKernelPoly T) eta).mulVecLin.ker).map f
  rw [←hspan,Submodule.map_span,←Set.range_comp]
  rfl

set_option pp.fullNames true
#print axioms firstKernelPoly_eval
#print axioms firstKernelPoly_eval_iff
#print axioms firstWord_of_polynomial_kernel
#print axioms firstKernelWordEquiv
#print axioms first_conductor_dimension_open
end M3Integration
