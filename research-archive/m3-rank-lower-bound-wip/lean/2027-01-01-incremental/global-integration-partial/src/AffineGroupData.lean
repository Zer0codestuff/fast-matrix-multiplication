import ProjectiveGroupZeroFree
import ZeroFreeHankelDichotomy
import ConicAffineChart

/-! Projective dyad groups with a zero-free five-dimensional product
and at least seven nodes have common affine conic parameter data on
all labels, including inactive zero coordinates. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem affine_group_data_of_many
    (a b:I→Fin 3→K)
    (hz:∀ x y:Fin 3→K,x≠0→y≠0→evalBank a x*evalBank b y≠0)
    (he:Module.finrank K (Submodule.span K (Set.range fun i=>Matrix.vecMulVec (a i) (b i)))=5)
    (hn:7≤(projectiveGroups (fun i=>Matrix.vecMulVec (a i) (b i))).card) :
    let n:Nat:=(projectiveGroups (fun i=>Matrix.vecMulVec (a i) (b i))).card
    ∃ A B:(Fin 3→K)≃ₗ[K](Fin 3→K),∃ t:Fin n→K,∃ g:I→Fin n,∃ k:I→K,
      Function.Injective t ∧
      (∀ j:Fin n,∃ i:I,g i=j ∧ k i≠0) ∧
      (∀ i,Matrix.vecMulVec (a i) (b i)=k i •
        Matrix.vecMulVec (A (binaryQuadratic 1 (t (g i)))) (B (binaryQuadratic 1 (t (g i))))) := by
  classical
  dsimp only
  let w:=fun i=>Matrix.vecMulVec (a i) (b i)
  let J:=ProjectiveGroup w
  let aa:=fun j:J=>a (groupRepresentative w j)
  let bb:=fun j:J=>b (groupRepresentative w j)
  let n:Nat:=(projectiveGroups w).card
  have hn':7≤n:=hn
  have hcard:Fintype.card J=n := Fintype.card_coe _
  have heq:Submodule.span K (Set.range fun j=>Matrix.vecMulVec (aa j) (bb j))=
      Submodule.span K (Set.range w) := (dyadGroup_span w).symm
  have ha (j:J):aa j≠0 := by
    intro h
    have hh:Matrix.vecMulVec (aa j) (bb j)≠0:=(groupRepresentative_spec w j).1
    exact hh (by simp [h])
  have hb (j:J):bb j≠0 := by
    intro h
    have hh:Matrix.vecMulVec (aa j) (bb j)≠0:=(groupRepresentative_spec w j).1
    exact hh (by simp [h])
  have hDistinct (j k:J) (hjk:j≠k):
      Matrix.vecMulVec (aa k) (bb k)∉K∙Matrix.vecMulVec (aa j) (bb j):=
    dyadGroup_distinct w j k hjk
  obtain hsmall|⟨A0,B0,hAB⟩:=zeroFree_five_dyad_dichotomy aa bb ha hb hDistinct
    (projectiveGroup_zeroFree a b hz) (by rw [heq];exact he)
  · omega
  obtain ⟨A,B,t0,c,d,ht0,hc,hd,hA,hB⟩:=common_affine_conic_chart aa bb hDistinct A0 B0 hAB
  let e:J≃Fin n:=Fintype.equivFinOfCardEq hcard
  let t:Fin n→K:=fun j=>t0 (e.symm j)
  let g:I→Fin n:=fun i=>match labelGroup w i with
    | none=>⟨0,by omega⟩
    | some j=>e j
  let k:I→K:=fun i=>match labelGroup w i with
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
        simp [k,hi,hh]
    | some j =>
        have hwi:Matrix.vecMulVec (a i) (b i)=labelWeight w i • Matrix.vecMulVec (aa j) (bb j):=
          (labelWeight_spec w i j hi).2
        rw [hwi,hA,hB]
        ext p q
        simp [k,g,t,hi,Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
        ring

#print axioms affine_group_data_of_many
end M3Integration
