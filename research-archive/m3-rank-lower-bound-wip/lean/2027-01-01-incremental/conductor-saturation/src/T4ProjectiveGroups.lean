import ThreeFourConic
import GenericDyadGroups
import FullLiteralVBank
/-! Once the maximal second conductor realizes the full zero-beta code,
projective dyad groups have proportional literal V factors. The exact
V-bank spans dimension nine, forcing at least nine groups, without any
sharp arbitrary coefficient capacity premise. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem dyad_equal_implies_eval_product (a:I→Fin 3→K) (b:I→Fin 4→K)
    (i j:I) (c:K) (he:Matrix.vecMulVec (a i) (b i)=c•Matrix.vecMulVec (a j) (b j))
    (x:Fin 3→K) (y:Fin 4→K) :
    evalBank a x i*evalBank b y i=c*(evalBank a x j*evalBank b y j) := by
  let f := (dotLin x).comp (rightApply (S:=Fin 3) y)
  have hh := congrArg f he
  rw [map_smul] at hh
  change dotProduct x ((Matrix.vecMulVec (a i) (b i)).mulVec y)=
    c*dotProduct x ((Matrix.vecMulVec (a j) (b j)).mulVec y) at hh
  simpa [evalBank,Matrix.vecMulVec_mulVec,dotProduct_smul,dotProduct_comm x,mul_assoc,mul_comm,mul_left_comm] using hh

theorem dyad_equal_implies_code_coord (a:I→Fin 3→K) (b:I→Fin 4→K)
    (i j:I) (c:K) (he:Matrix.vecMulVec (a i) (b i)=c•Matrix.vecMulVec (a j) (b j)) :
    ∀ w∈dyadCode a b,w i=c*w j := by
  let f : (I→K)→ₗ[K] K := LinearMap.proj i-c•LinearMap.proj j
  have hle : dyadCode a b≤f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
    change evalBank a x i*evalBank b y i-c*(evalBank a x j*evalBank b y j)=0
    rw [dyad_equal_implies_eval_product a b i j c he x y,sub_self]
  intro w hw
  exact sub_eq_zero.mp (hle hw)

theorem t4_grouped_bank_conic
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h : T.BrentExact) (eta:Fin 3→K)
    (hgen : MatrixPairProjectionGeneric T.V eta) (hV:∀ i,T.V i≠0)
    (a:I→Fin 3→K) (b:I→Fin 4→K) (ha:∀ i,a i≠0) (hb:∀ i,b i≠0)
    (hspan:Module.finrank K (dyadCode a b)=6)
    (hz:∀ x:Fin 3→K,∀ y:Fin 4→K,x≠0→y≠0→evalBank a x*evalBank b y≠0)
    (hfull:∀ B:Matrix (Fin 3) (Fin 3) K,B.mulVec eta=0→T.beta B∈dyadCode a b) :
    ∃ A:(Fin 3→K)≃ₗ[K](Fin 3→K),∀ i,conicEquation (A.symm (a i))=0 := by
  classical
  let w : I→Matrix (Fin 3) (Fin 4) K := fun i=>Matrix.vecMulVec (a i) (b i)
  let J := ProjectiveGroup w
  let rep : J→I := groupRepresentative w
  let a' : J→Fin 3→K := fun j=>a (rep j)
  let b' : J→Fin 4→K := fun j=>b (rep j)
  have hgroup (i:I) : ∃ g:J,labelGroup w i=some g := by
    cases he:labelGroup w i with
    | none => exact False.elim (rankone_dyad_ne_zero _ _ (ha i) (hb i) ((labelGroup_none_iff w i).mp he))
    | some g => exact ⟨g,rfl⟩
  have hprop (i:I) (g:J) (hi:labelGroup w i=some g) : T.V i∈K∙T.V (rep g) := by
    obtain ⟨c,hc,he⟩ := groupRepresentative_proportional w i g hi
    apply T.beta_restriction_proportional_literal eta hgen i (rep g) (hV _) c
    intro B hB
    exact dyad_equal_implies_code_coord a b i (rep g) c he (T.beta B) (hfull B hB)
  have hspanV : Submodule.span K (Set.range T.V)≤Submodule.span K (Set.range fun g:J=>T.V (rep g)) := by
    apply Submodule.span_le.mpr
    rintro V ⟨i,rfl⟩
    obtain ⟨g,hg⟩ := hgroup i
    have hle : K∙T.V (rep g)≤Submodule.span K (Set.range fun g:J=>T.V (rep g)) :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨g,rfl⟩)
    exact hle (hprop i g hg)
  rw [h.literalV_span_top] at hspanV
  have hcount : 9≤Fintype.card J := by
    have hd := Submodule.finrank_mono hspanV
    simp only [finrank_top,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self] at hd
    have hmax := finrank_range_le_card (R:=K) (fun g:J=>T.V (rep g))
    change Module.finrank K (Submodule.span K (Set.range fun g:J=>T.V (rep g)))≤Fintype.card J at hmax
    omega
  have hspan' : Module.finrank K (Submodule.span K (Set.range fun g:J=>Matrix.vecMulVec (a' g) (b' g)))=6 := by
    rw [← dyadGroup_span w]
    rwa [dyadCode_rank_eq_span] at hspan
  have hcode : Module.finrank K (dyadCode a' b')=6 := by rwa [dyadCode_rank_eq_span]
  have hzero' (x:Fin 3→K) (y:Fin 4→K) (hx:x≠0) (hy:y≠0) : evalBank a' x*evalBank b' y≠0 := by
    intro he
    apply hz x y hx hy
    funext i
    obtain ⟨g,hg⟩ := hgroup i
    obtain ⟨c,hc,hw⟩ := groupRepresentative_proportional w i g hg
    change evalBank a x i*evalBank b y i=0
    rw [dyad_equal_implies_eval_product a b i (rep g) c hw]
    have he' := congrFun he g
    change evalBank a x (rep g)*evalBank b y (rep g)=0 at he'
    rw [he',mul_zero]
  have hDistinct (g k:J) (hgk:g≠k) : Matrix.vecMulVec (a' k) (b' k)∉K∙Matrix.vecMulVec (a' g) (b' g) :=
    dyadGroup_distinct w g k hgk
  obtain ⟨haRank,hbRank⟩ := zeroFree_critical_three_four_MDS a' b' (by simp) (by simp) hcode
    (fun g=>ha (rep g)) (fun g=>hb (rep g)) hDistinct hzero'
  obtain ⟨A,hA⟩ := critical_three_four_dyads_all_conic a' b' (fun g=>ha (rep g))
    (fun g=>hb (rep g)) (by omega) haRank hbRank hspan'
  refine ⟨A,fun i=>?_⟩
  obtain ⟨g,hg⟩ := hgroup i
  obtain ⟨c,hc,hw⟩ := groupRepresentative_proportional w i g hg
  obtain ⟨d,hd,he⟩ := dyad_equal_implies_first_proportional (a i) (a (rep g)) (b i) (b (rep g)) (ha i) (hb i) c hw
  rw [he,map_smul,conicEquation_smul,show conicEquation (A.symm (a (rep g)))=0 from hA g,mul_zero]

#print axioms t4_grouped_bank_conic
end M3Integration
