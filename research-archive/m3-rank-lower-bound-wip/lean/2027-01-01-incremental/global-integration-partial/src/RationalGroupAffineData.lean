import RationalProjectiveGroups

/-! Rational chart with actual labels. All projective groups are
formed in the fraction field, but MDS ranks were certified from a
dense specialization into the algebraically closed ground field. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration.RationalConic
open MvPolynomial Module
variable {F I:Type*} [Field F] [Infinite F] [Fintype I] [DecidableEq I]

theorem affine_group_data_of_many_MDS
    (a b:I→Fin 3→F)
    (haRank:∀ H:Finset (ProjectiveGroup (fun i=>Matrix.vecMulVec (a i) (b i))),
      min 3 H.card≤Module.finrank F (Submodule.span F (Set.range fun j:↥H=>a (groupRepresentative (fun i=>Matrix.vecMulVec (a i) (b i)) j.val))))
    (hbRank:∀ H:Finset (ProjectiveGroup (fun i=>Matrix.vecMulVec (a i) (b i))),
      min 3 H.card≤Module.finrank F (Submodule.span F (Set.range fun j:↥H=>b (groupRepresentative (fun i=>Matrix.vecMulVec (a i) (b i)) j.val))))
    (he:Module.finrank F (Submodule.span F (Set.range fun i=>Matrix.vecMulVec (a i) (b i)))=5)
    (hn:7≤(projectiveGroups (fun i=>Matrix.vecMulVec (a i) (b i))).card) :
    let n:Nat:=(projectiveGroups (fun i=>Matrix.vecMulVec (a i) (b i))).card
    ∃ A B:(Fin 3→F)≃ₗ[F](Fin 3→F),∃ t:Fin n→F,∃ g:I→Fin n,∃ k:I→F,
      Function.Injective t ∧
      (∀ j:Fin n,∃ i:I,g i=j ∧ k i≠0) ∧
      (∀ i,Matrix.vecMulVec (a i) (b i)=k i •
        Matrix.vecMulVec (A (binaryQuadratic 1 (t (g i)))) (B (binaryQuadratic 1 (t (g i))))) := by
  dsimp only
  let w:=fun i=>Matrix.vecMulVec (a i) (b i)
  let J:=ProjectiveGroup w
  let aa:=fun j:J=>a (groupRepresentative w j)
  let bb:=fun j:J=>b (groupRepresentative w j)
  let n:Nat:=(projectiveGroups w).card
  have hn':7≤n:=hn
  have hcard:Fintype.card J=n := Fintype.card_coe _
  have heq:Submodule.span F (Set.range fun j=>Matrix.vecMulVec (aa j) (bb j))=
      Submodule.span F (Set.range w) := (dyadGroup_span w).symm
  have ha (j:J):aa j≠0 := by
    intro h
    have hh:Matrix.vecMulVec (aa j) (bb j)≠0:=(groupRepresentative_spec w j).1
    exact hh (by simp [h])
  have hb (j:J):bb j≠0 := by
    intro h
    have hh:Matrix.vecMulVec (aa j) (bb j)≠0:=(groupRepresentative_spec w j).1
    exact hh (by simp [h])
  have hDistinct (j k:J) (hjk:j≠k):Matrix.vecMulVec (aa k) (bb k)∉F∙Matrix.vecMulVec (aa j) (bb j):=
    dyadGroup_distinct w j k hjk
  obtain ⟨A0,B0,hAB⟩:=mds_seven_dyad_Hankel aa bb ha hb hDistinct haRank hbRank (by rw [heq];exact he) (by omega)
  have hAB'(j:J):∃ l m c d:F,(l≠0∨m≠0)∧c≠0∧d≠0∧
      aa j=c • A0 (binaryQuadratic l m)∧bb j=d • B0 (binaryQuadratic l m):=
    hAB (aa j) (bb j) (ha j) (hb j) (Submodule.subset_span ⟨j,rfl⟩)
  obtain ⟨A,B,t0,c,d,ht0,hc,hd,hA,hB⟩:=common_affine_conic_chart aa bb hDistinct A0 B0 hAB'
  let e:J≃Fin n:=Fintype.equivFinOfCardEq hcard
  let t:Fin n→F:=fun j=>t0 (e.symm j)
  let g:I→Fin n:=fun i=>match labelGroup w i with
    | none=>⟨0,by omega⟩
    | some j=>e j
  let k:I→F:=fun i=>match labelGroup w i with
    | none=>0
    | some j=>labelWeight w i*c j*d j
  refine ⟨A,B,t,g,k,ht0.comp e.symm.injective,?_ ,?_⟩
  · intro j
    let i:=groupRepresentative w (e.symm j)
    have hi:labelGroup w i=some (e.symm j):=groupRepresentative_label w _
    have hwi:labelWeight w i≠0:=(labelWeight_spec w i _ hi).1
    exact ⟨i,by simp [g,hi],by simp [k,hi,hwi,hc,hd]⟩
  · intro i
    cases hi:labelGroup w i with
    | none =>
        have hh:Matrix.vecMulVec (a i) (b i)=0:=(labelGroup_none_iff w i).mp hi
        simp [k,g,hi,hh]
    | some j =>
        have hwi:Matrix.vecMulVec (a i) (b i)=labelWeight w i • Matrix.vecMulVec (aa j) (bb j):=
          (labelWeight_spec w i j hi).2
        rw [hwi,hA,hB]
        ext p q
        simp [k,g,t,hi,Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
        ring

set_option pp.fullNames true
#print axioms affine_group_data_of_many_MDS
end M3Integration.RationalConic
