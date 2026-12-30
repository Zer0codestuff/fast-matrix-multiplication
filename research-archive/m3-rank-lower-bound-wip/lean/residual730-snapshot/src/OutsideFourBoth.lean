import OutsideFourExact
/-! The exact same mixed label and four outside factors work in both
held banks, by transpose/cyclic invariance of Brent. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Atoms M3Conductor
variable {K P Q S I : Type*} [Field K] [Infinite K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

theorem outside_four_both {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (a0 a1:P→K) (r0 r1:S→K) (ha0:a0≠0) (ha1:a1≠0) (hr0:r0≠0) (hr1:r1≠0)
    (hac:K∙a1≠K∙a0) (hrc:K∙r1≠K∙r0)
    (hq:Fintype.card Q=3)
    (h3:(activeSlice T (Matrix.vecMulVec a0 r0)).card=3)
    (h5:5≤(activeSlice T (Matrix.vecMulVec a1 r1)).card)
    (h4:(activeSlice T (Matrix.vecMulVec a1 r1)\activeSlice T (Matrix.vecMulVec a0 r0)).card≤4) :
    let G0:=activeSlice T (Matrix.vecMulVec a0 r0)
    let G1:=activeSlice T (Matrix.vecMulVec a1 r1)
    let O:=G1\G0
    ∃ l:I,G1∩G0={l} ∧ O.card=4 ∧
      activeU T O=pointBank a1⊔K∙T.U l ∧
      activeU T.reverse.rotate O=pointBank r1⊔K∙(T.V l).transpose ∧
      LinearIndependent K (fun i:{j // j∈O}=>T.U i.val) ∧
      LinearIndependent K (fun i:{j // j∈O}=>(T.V i.val).transpose) := by
  classical
  let G0:=activeSlice T (Matrix.vecMulVec a0 r0)
  let G1:=activeSlice T (Matrix.vecMulVec a1 r1)
  let O:=G1\G0
  have e0:activeSlice T.reverse.rotate (Matrix.vecMulVec r0 a0)=G0:=
    activeSlice_reverse_rotate_outer T a0 r0
  have e1:activeSlice T.reverse.rotate (Matrix.vecMulVec r1 a1)=G1:=
    activeSlice_reverse_rotate_outer T a1 r1
  obtain ⟨l,hl,hO,hu,hli⟩:=outside_four_exact h a0 a1 r0 r1 ha0 ha1 hr0 hr1 hac hrc hq h3 h5 h4
  let F : Finset I→Finset I→Prop := fun A B =>
    ∃ l:I,B∩A={l} ∧ (B\A).card=4 ∧
      activeU T.reverse.rotate (B\A)=pointBank r1⊔K∙(T.V l).transpose ∧
      LinearIndependent K (fun i:{j // j∈B\A}=>(T.V i.val).transpose)
  have hh:F (activeSlice T.reverse.rotate (Matrix.vecMulVec r0 a0))
      (activeSlice T.reverse.rotate (Matrix.vecMulVec r1 a1)) :=
    outside_four_exact h.reverse.rotate r0 r1 a0 a1 hr0 hr1 ha0 ha1 hrc hac hq
      (by rw [e0]; exact h3) (by rw [e1]; exact h5) (by rw [e1,e0]; exact h4)
  have hh':F G0 G1:=by rwa [e0,e1] at hh
  obtain ⟨l',hl',_,hv,hvli⟩:=hh'
  change G1∩G0={l} at hl
  have he:l'=l:=Finset.singleton_injective (hl'.symm.trans hl)
  subst l'
  exact ⟨l,hl,hO,hu,hv,hli,hvli⟩

#print axioms outside_four_both
end M3Low223
