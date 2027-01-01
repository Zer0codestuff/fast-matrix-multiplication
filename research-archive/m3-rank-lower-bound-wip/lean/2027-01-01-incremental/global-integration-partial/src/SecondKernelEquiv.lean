import SecondKernelPolynomial

/-! Exact native second-conductor word/representative equivalence;
generic dimensions therefore come from a verified polynomial
kernel, rather than a choice of possibly incompatible witnesses. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor Module
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem secondWord_of_polynomial_kernel
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (x:ResponseUnknown I→K)
    (hx:x∈(specializedMatrix (secondKernelPoly T) eta).mulVecLin.ker) :
    secondWord x∈T.secondZ eta := by
  rcases (secondKernelPoly_eval_iff T eta x).mp hx with ⟨hb,hzero⟩
  intro m hm
  obtain ⟨u,rfl⟩:=hm
  let B:MatThree K:=∑ p:Fin 3,u p • secondBank x p
  have hB:B.mulVec eta=0:=by
    simp [B,Matrix.sum_mulVec,Matrix.smul_mulVec,hzero]
  refine ⟨B,hB,?_⟩
  funext i
  change T.beta B i=T.maskLin eta u i*secondWord x i
  rw [T.maskLin_dot]
  change T.betaLin (∑ p:Fin 3,u p • secondBank x p) i=dotProduct u ((T.U i).mulVec eta)*secondWord x i
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    MatrixTape.betaLin_apply,hb,dotProduct,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  ring

def secondWordLin : (ResponseUnknown I→K)→ₗ[K](I→K) where
  toFun := secondWord
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def secondKernelWordEquiv
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K) :
    (specializedMatrix (secondKernelPoly T) eta).mulVecLin.ker≃ₗ[K]T.secondZ eta := by
  let A:=(specializedMatrix (secondKernelPoly T) eta).mulVecLin.ker
  let f:A→ₗ[K]T.secondZ eta:=
    { toFun := fun x=>⟨secondWord x.val,secondWord_of_polynomial_kernel T eta x.val x.property⟩
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y he
    have hword:secondWord x.val=secondWord y.val:=congrArg Subtype.val he
    have hx:=(secondKernelPoly_eval_iff T eta x.val).mp x.property
    have hy:=(secondKernelPoly_eval_iff T eta y.val).mp y.property
    have hrep(p:Fin 3):secondBank x.val p=secondBank y.val p:=by
      apply h.betaLin_injective
      funext i
      rw [MatrixTape.betaLin_apply,MatrixTape.betaLin_apply,hx.1,hy.1,hword]
    apply Subtype.ext
    funext i
    cases i with
    | inl i=>exact congrFun hword i
    | inr j=>exact congrFun (congrFun (hrep j.1) j.2.1) j.2.2
  · intro z
    let x:ResponseUnknown I→K:=Sum.elim z.val (fun a=>(h.secondRep eta (Pi.single a.1 1) z).val a.2.1 a.2.2)
    have hword:secondWord x=z.val:=rfl
    have hrep(p:Fin 3):secondBank x p=(h.secondRep eta (Pi.single p 1) z).val:=rfl
    have hker:x∈A:=by
      apply (secondKernelPoly_eval_iff T eta x).mpr
      refine ⟨fun p i=>?_,fun p=>?_⟩
      · rw [hrep,hword,←MatrixTape.betaLin_apply,h.beta_secondRep]
        change T.maskLin eta (Pi.single p 1) i*z.val i=_
        rw [T.maskLin_dot,single_dotProduct,one_mul]
      · rw [hrep]
        exact h.secondRep_zero eta _ z
    exact ⟨⟨x,hker⟩,Subtype.ext hword⟩

theorem second_conductor_dimension_open
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) :
    ∃ (r:Nat) (q:Fin r→ResponseUnknown I→MvPolynomial (Fin 3) K)
      (p:MvPolynomial (Fin 3) K),p≠0 ∧
      (∀ k i,∑ j,secondKernelPoly T i j*q k j=0) ∧
      ∀ eta:Fin 3→K,MvPolynomial.eval eta p≠0→
        Module.finrank K (T.secondZ eta)=r∧
        ∀ k:Fin r, secondWord (fun j=>MvPolynomial.eval eta (q k j))∈T.secondZ eta := by
  obtain ⟨q,p,hp,hnull,hopen⟩:=polynomial_kernel_open (secondKernelPoly T)
  let r:=Module.finrank (PolyFraction (Fin 3) K) (symbolicMatrix (secondKernelPoly T)).mulVecLin.ker
  refine ⟨r,q,p,hp,hnull,?_⟩
  intro eta hη
  obtain ⟨hLI,hspan⟩:=hopen eta hη
  have hdim:=finrank_span_eq_card hLI
  rw [Fintype.card_fin,hspan,(secondKernelWordEquiv h eta).finrank_eq] at hdim
  refine ⟨hdim,fun k=>secondWord_of_polynomial_kernel T eta _ (hspan ▸ Submodule.subset_span ⟨k,rfl⟩)⟩

set_option pp.fullNames true
#print axioms secondWord_of_polynomial_kernel
#print axioms secondKernelWordEquiv
#print axioms second_conductor_dimension_open
end M3Integration
