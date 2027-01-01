import PolynomialDyadFrameOpen
import RationalAffineChart

/-! A single dense ground specialization transfers the exact MDS
properties to the fraction field, without requiring that field to
be algebraically closed. The actual field-only chart then gives
rational conic gauges. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open MvPolynomial Module
variable {K σ I J:Type*} [Field K] [IsAlgClosed K] [Finite σ]
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem finite_univ_family_span
    {F X H:Type*} [Field F] [AddCommGroup X] [Module F X] [Fintype H]
    (w:H→X) : Submodule.span F (Set.range fun i:↥(Finset.univ:Finset H)=>w i.val)=Submodule.span F (Set.range w) := by
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i,Finset.mem_univ _⟩,rfl⟩

set_option maxHeartbeats 800000 in
theorem polynomial_dyad_symbolic_MDS
    (a b:Fin 3→I→MvPolynomial σ K) (rep:J→I)
    (Good:(σ→K)→Prop) (hDense:PolynomiallyDense Good)
    (hGood:∀ eta,Good eta→
      (∀ x y:Fin 3→K,x≠0→y≠0→evalBank (specializedColumns a eta) x*evalBank (specializedColumns b eta) y≠0) ∧
      Module.finrank K (dyadCode (specializedColumns a eta) (specializedColumns b eta))=5)
    (hAct:∀ j,Matrix.vecMulVec (symbolicColumns a (rep j)) (symbolicColumns b (rep j))≠0)
    (hDist:∀ j k,j≠k→Matrix.vecMulVec (symbolicColumns a (rep k)) (symbolicColumns b (rep k))∉
      (PolyFraction σ K)∙Matrix.vecMulVec (symbolicColumns a (rep j)) (symbolicColumns b (rep j)))
    (hCover:∀ i,Matrix.vecMulVec (symbolicColumns a i) (symbolicColumns b i)=0∨
      ∃ j,Matrix.vecMulVec (symbolicColumns a i) (symbolicColumns b i)∈
        (PolyFraction σ K)∙Matrix.vecMulVec (symbolicColumns a (rep j)) (symbolicColumns b (rep j))) :
    let F:=PolyFraction σ K
    let A:=symbolicColumns a∘rep
    let B:=symbolicColumns b∘rep
    (∀ H:Finset J,min 3 H.card≤Module.finrank F (Submodule.span F (Set.range fun j:↥H=>A j.val))) ∧
    (∀ H:Finset J,min 3 H.card≤Module.finrank F (Submodule.span F (Set.range fun j:↥H=>B j.val))) ∧
    Module.finrank F (Submodule.span F (Set.range fun j=>Matrix.vecMulVec (A j) (B j)))=5 := by
  let F:=PolyFraction σ K
  let W:=polynomialDyadColumns a b
  let aR:Fin 3→J→MvPolynomial σ K:=fun p j=>a p (rep j)
  let bR:Fin 3→J→MvPolynomial σ K:=fun p j=>b p (rep j)
  obtain ⟨pW,hpW,hOpenW⟩:=polynomial_all_subset_ranks_open W
  obtain ⟨pA,hpA,hOpenA⟩:=polynomial_all_subset_ranks_open aR
  obtain ⟨pB,hpB,hOpenB⟩:=polynomial_all_subset_ranks_open bR
  obtain ⟨eta,hη,hG⟩:=hDense (pW*pA*pB) (mul_ne_zero (mul_ne_zero hpW hpA) hpB)
  simp only [map_mul] at hη
  have hw:polynomialFamilyRankStable W eta:=hOpenW eta (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hη).1).1
  have ha:=hOpenA eta (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hη).1).2
  have hb:=hOpenB eta (mul_ne_zero_iff.mp hη).2
  let aa:=specializedColumns a eta
  let bb:=specializedColumns b eta
  let w:I→MatThree K:=fun i=>Matrix.vecMulVec (aa i) (bb i)
  let ws:I→MatThree F:=fun i=>Matrix.vecMulVec (symbolicColumns a i) (symbolicColumns b i)
  have hWsym(i:I):symbolicColumns W i=flattenThreeDyad (ws i):=polynomialDyad_symbolic_flat a b i
  have hWval(i:I):specializedColumns W eta i=flattenThreeDyad (w i):=polynomialDyad_specialized_flat a b eta i
  have hSAct(j:J):symbolicColumns W (rep j)≠0:=by
    rw [hWsym]
    exact fun hz=>hAct j (flattenThreeDyad.injective (hz.trans (map_zero flattenThreeDyad).symm))
  have hA(j:J):w (rep j)≠0:=by
    intro hz
    apply hSAct j
    apply (polynomial_rankStable_zero_iff W eta hw (rep j)).mp
    rw [hWval,hz,map_zero]
  have hA1(j:J):aa (rep j)≠0:=fun hz=>hA j (by simp [w,hz])
  have hB1(j:J):bb (rep j)≠0:=fun hz=>hA j (by simp [w,hz])
  have hDist0(j k:J)(hjk:j≠k):w (rep k)∉K∙w (rep j):=by
    intro hh
    apply hDist j k hjk
    apply (flattenThreeDyad_line_iff _ _).mp
    rw [←hWsym,←hWsym]
    apply (polynomial_rankStable_line_iff W eta hw (rep j) (rep k) (hSAct j)).mp
    rw [hWval,hWval]
    exact (flattenThreeDyad_line_iff _ _).mpr hh
  have hCover0(i:I):w i=0∨∃ j,w i∈K∙w (rep j):=by
    rcases hCover i with hz|⟨j,hj⟩
    · left
      apply flattenThreeDyad.injective
      rw [←hWval,map_zero]
      apply (polynomial_rankStable_zero_iff W eta hw i).mpr
      rw [hWsym,show ws i=0 from hz,map_zero]
    · right
      refine ⟨j,(flattenThreeDyad_line_iff _ _).mp ?_⟩
      rw [←hWval,←hWval]
      apply (polynomial_rankStable_line_iff W eta hw (rep j) i (hSAct j)).mpr
      rw [hWsym,hWsym]
      exact (flattenThreeDyad_line_iff _ _).mpr hj
  have hZ:=dyad_group_family_zeroFree aa bb rep hCover0 (hGood eta hG).1
  have hSpan:=dyad_group_family_span w rep hCover0
  have hW5:Module.finrank K (Submodule.span K (Set.range w))=5:=by
    rw [←dyadCode_rank_eq_span]
    exact (hGood eta hG).2
  have hR5:Module.finrank K (dyadCode (aa∘rep) (bb∘rep))=5:=by
    rw [dyadCode_rank_eq_span]
    change Module.finrank K (Submodule.span K (Set.range fun j=>w (rep j)))=5
    rw [hSpan,hW5]
  obtain ⟨_,_,hMA,hMB⟩:=zeroFree_dyad_MDS (aa∘rep) (bb∘rep) (by decide) (by decide)
    hR5 hA1 hB1 hDist0 hZ
  have hWFull:=hw Finset.univ
  rw [finite_univ_family_span,finite_univ_family_span] at hWFull
  rw [show specializedColumns W eta=(fun i=>flattenThreeDyad (w i)) from funext hWval,
    show symbolicColumns W=(fun i=>flattenThreeDyad (ws i)) from funext hWsym,
    flattenThreeDyad_span_rank,flattenThreeDyad_span_rank,hW5] at hWFull
  have hSspan:=dyad_group_family_span ws rep hCover
  refine ⟨?_,?_,?_⟩
  · intro H
    exact (ha H) ▸ hMA H
  · intro H
    exact (hb H) ▸ hMB H
  · change Module.finrank F (Submodule.span F (Set.range fun j=>ws (rep j)))=5
    rw [hSspan,←hWFull]

set_option pp.fullNames true
#print axioms polynomial_dyad_symbolic_MDS
end M3Integration
