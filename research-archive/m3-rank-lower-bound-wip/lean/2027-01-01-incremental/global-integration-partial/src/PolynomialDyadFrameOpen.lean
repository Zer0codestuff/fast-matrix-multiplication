import PolynomialGroupStability
import PolynomialDenseSource
import OffDiagonalConic

import DyadMDS

/-! Polynomial dyads, flattened to literal coordinate columns.
The rank-open lemma transports all projective group memberships
and all first/second subfamily ranks to the rational source. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open MvPolynomial Module M3Native M3Conductor M3Foundation
variable {K σ I J:Type*} [Field K] [Finite σ] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def flattenThreeDyad {F:Type*} [Field F] : MatThree F≃ₗ[F](Fin 3×Fin 3→F) where
  toFun M p:=M p.1 p.2
  invFun v p q:=v (p,q)
  left_inv M:=rfl
  right_inv v:=by funext p;cases p;rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def polynomialDyadColumns (a b:Fin 3→I→MvPolynomial σ K) : Fin 3×Fin 3→I→MvPolynomial σ K :=
  fun p i=>a p.1 i*b p.2 i

theorem polynomialDyad_symbolic_flat (a b:Fin 3→I→MvPolynomial σ K) (i:I) :
    symbolicColumns (polynomialDyadColumns a b) i=flattenThreeDyad
      (Matrix.vecMulVec (symbolicColumns a i) (symbolicColumns b i)) := by
  funext p
  exact map_mul _ _ _

theorem polynomialDyad_specialized_flat (a b:Fin 3→I→MvPolynomial σ K) (eta:σ→K) (i:I) :
    specializedColumns (polynomialDyadColumns a b) eta i=flattenThreeDyad
      (Matrix.vecMulVec (specializedColumns a eta i) (specializedColumns b eta i)) := by
  funext p
  exact map_mul _ _ _

theorem flattenThreeDyad_line_iff {F:Type*} [Field F] (X Y:MatThree F) :
    flattenThreeDyad Y∈F∙flattenThreeDyad X↔Y∈F∙X := by
  constructor
  · intro h
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
    refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
    apply flattenThreeDyad.injective
    rwa [map_smul]
  · intro h
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
    exact Submodule.mem_span_singleton.mpr ⟨c,by rw [←map_smul,hc]⟩

theorem flattenThreeDyad_span_rank {F H:Type*} [Field F] (M:H→MatThree F) :
    Module.finrank F (Submodule.span F (Set.range fun i=>flattenThreeDyad (M i)))=
      Module.finrank F (Submodule.span F (Set.range M)) := by
  have he:(Submodule.span F (Set.range M)).map flattenThreeDyad.toLinearMap=
      Submodule.span F (Set.range fun i=>flattenThreeDyad (M i)) := by
    rw [Submodule.map_span,←Set.range_comp]
    rfl
  rw [←he,LinearEquiv.finrank_map_eq]

theorem dyad_group_family_span {F:Type*} [Field F] (w:I→MatThree F) (rep:J→I)
    (hCover:∀ i,w i=0∨∃ j,w i∈F∙w (rep j)) :
    Submodule.span F (Set.range fun j=>w (rep j))=Submodule.span F (Set.range w) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨rep j,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases hCover i with hz|⟨j,hj⟩
    · rw [hz];exact Submodule.zero_mem _
    · have hmem:w (rep j)∈Submodule.span F (Set.range fun j=>w (rep j)):=Submodule.subset_span ⟨j,rfl⟩
      exact ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem) hj

theorem dyad_group_family_zeroFree {F:Type*} [Field F]
    (a b:I→Fin 3→F) (rep:J→I)
    (hCover:∀ i,Matrix.vecMulVec (a i) (b i)=0∨
      ∃ j,Matrix.vecMulVec (a i) (b i)∈F∙Matrix.vecMulVec (a (rep j)) (b (rep j)))
    (hz:∀ x y:Fin 3→F,x≠0→y≠0→evalBank a x*evalBank b y≠0) :
    ∀ x y:Fin 3→F,x≠0→y≠0→evalBank (a∘rep) x*evalBank (b∘rep) y≠0 := by
  intro x y hx hy he
  apply hz x y hx hy
  funext i
  let Fprobe:Module.Dual F (MatThree F):=(dotLin x).comp (rightApply y)
  have hp(u v:Fin 3→F):Fprobe (Matrix.vecMulVec u v)=dotProduct u x*dotProduct v y:=by
    change dotProduct x ((Matrix.vecMulVec u v).mulVec y)=_
    rw [Matrix.vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,dotProduct_comm x u]
    simp [smul_eq_mul,mul_comm]
  change dotProduct (a i) x*dotProduct (b i) y=0
  rw [←hp]
  rcases hCover i with hi|⟨j,hj⟩
  · rw [hi,map_zero]
  · obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hj
    rw [←hc,map_smul,hp]
    have hh:=congrFun he j
    change dotProduct (a (rep j)) x*dotProduct (b (rep j)) y=0 at hh
    rw [hh,smul_zero]

set_option pp.fullNames true
#print axioms polynomialDyad_symbolic_flat
#print axioms polynomialDyad_specialized_flat
#print axioms flattenThreeDyad_span_rank
#print axioms dyad_group_family_span
#print axioms dyad_group_family_zeroFree
end M3Integration
