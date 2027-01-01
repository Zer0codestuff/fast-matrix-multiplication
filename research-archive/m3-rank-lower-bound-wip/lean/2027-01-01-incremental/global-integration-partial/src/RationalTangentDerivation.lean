import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing

/-! Directional derivatives on a rational function field in every
characteristic via the universal property of the fraction ring
and dual numbers. No separability assumption or algebraic-closure
derivation extension is made. -/
noncomputable section
open Classical
namespace M3Integration
open MvPolynomial IsLocalization

variable (K:Type*) [Field K]
abbrev RationalSource := FractionRing (MvPolynomial (Fin 3) K)
abbrev TangentDual := TrivSqZeroExt (RationalSource K) (RationalSource K)

def sourceCoord (i:Fin 3) : RationalSource K :=
  algebraMap (MvPolynomial (Fin 3) K) (RationalSource K) (MvPolynomial.X i)

def sourceConstant (a:K) : RationalSource K :=
  algebraMap (MvPolynomial (Fin 3) K) (RationalSource K) (MvPolynomial.C a)

def tangentConstHom : K→+*TangentDual K :=
  (TrivSqZeroExt.inlHom _ _).comp
    ((algebraMap (MvPolynomial (Fin 3) K) (RationalSource K)).comp MvPolynomial.C)

def tangentCoordVec (v:Fin 3→RationalSource K) : Fin 3→TangentDual K :=
  fun i=>⟨sourceCoord K i,v i⟩

def polynomialTangent (v:Fin 3→RationalSource K) :
    MvPolynomial (Fin 3) K→+*TangentDual K :=
  MvPolynomial.eval₂Hom (tangentConstHom K) (tangentCoordVec K v)

theorem polynomialTangent_C (v:Fin 3→RationalSource K) (a:K) :
    polynomialTangent K v (MvPolynomial.C a)=tangentConstHom K a :=
  MvPolynomial.eval₂Hom_C (tangentConstHom K) (tangentCoordVec K v) a

theorem polynomialTangent_X (v:Fin 3→RationalSource K) (i:Fin 3) :
    polynomialTangent K v (MvPolynomial.X i)=tangentCoordVec K v i :=
  MvPolynomial.eval₂Hom_X' (tangentConstHom K) (tangentCoordVec K v) i

theorem polynomialTangent_fst (v:Fin 3→RationalSource K) (p:MvPolynomial (Fin 3) K) :
    (polynomialTangent K v p).fst=algebraMap (MvPolynomial (Fin 3) K) (RationalSource K) p := by
  let fst:(TangentDual K)→+*RationalSource K:=(TrivSqZeroExt.fstHom (RationalSource K) (RationalSource K) (RationalSource K)).toRingHom
  have he:fst.comp (polynomialTangent K v)=algebraMap (MvPolynomial (Fin 3) K) (RationalSource K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change (polynomialTangent K v (MvPolynomial.C a)).fst=_
      rw [polynomialTangent_C]
      rfl
    · intro i
      change (polynomialTangent K v (MvPolynomial.X i)).fst=_
      rw [polynomialTangent_X]
      rfl
  exact RingHom.congr_fun he p

theorem polynomialTangent_units (v:Fin 3→RationalSource K)
    (p:nonZeroDivisors (MvPolynomial (Fin 3) K)) : IsUnit (polynomialTangent K v p.val) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst,polynomialTangent_fst,isUnit_iff_ne_zero]
  exact fun h=>(mem_nonZeroDivisors_iff_ne_zero.mp p.property)
    (IsFractionRing.injective (MvPolynomial (Fin 3) K) (RationalSource K) (by simpa using h))

def rationalTangentLift (v:Fin 3→RationalSource K) : RationalSource K→+*TangentDual K :=
  IsLocalization.lift (M:=nonZeroDivisors (MvPolynomial (Fin 3) K)) (polynomialTangent_units K v)

theorem rationalTangentLift_fst (v:Fin 3→RationalSource K) (x:RationalSource K) :
    (rationalTangentLift K v x).fst=x := by
  let fst:(TangentDual K)→+*RationalSource K:=(TrivSqZeroExt.fstHom (RationalSource K) (RationalSource K) (RationalSource K)).toRingHom
  have he:fst.comp (rationalTangentLift K v)=RingHom.id _ := by
    apply IsLocalization.ringHom_ext (M:=nonZeroDivisors (MvPolynomial (Fin 3) K))
    apply RingHom.ext
    intro p
    change (rationalTangentLift K v (algebraMap (MvPolynomial (Fin 3) K) (RationalSource K) p)).fst=algebraMap (MvPolynomial (Fin 3) K) (RationalSource K) p
    rw [rationalTangentLift,IsLocalization.lift_eq,polynomialTangent_fst]
  exact RingHom.congr_fun he x

def directionalD (v:Fin 3→RationalSource K) (x:RationalSource K) : RationalSource K :=
  (rationalTangentLift K v x).snd

theorem directionalD_add (v:Fin 3→RationalSource K) (x y:RationalSource K) :
    directionalD K v (x+y)=directionalD K v x+directionalD K v y := by
  simp [directionalD,TrivSqZeroExt.snd_add]

theorem directionalD_mul (v:Fin 3→RationalSource K) (x y:RationalSource K) :
    directionalD K v (x*y)=x*directionalD K v y+directionalD K v x*y := by
  have he:=map_mul (rationalTangentLift K v) x y
  have h:=congrArg TrivSqZeroExt.snd he
  rw [TrivSqZeroExt.snd_mul,rationalTangentLift_fst,rationalTangentLift_fst] at h
  exact h

theorem directionalD_constant (v:Fin 3→RationalSource K) (a:K) :
    directionalD K v (sourceConstant K a)=0 := by
  rw [directionalD,sourceConstant,rationalTangentLift,IsLocalization.lift_eq,polynomialTangent_C]
  rfl

theorem directionalD_coord (v:Fin 3→RationalSource K) (i:Fin 3) :
    directionalD K v (sourceCoord K i)=v i := by
  rw [directionalD,sourceCoord,rationalTangentLift,IsLocalization.lift_eq,polynomialTangent_X]
  rfl

set_option pp.fullNames true
#print axioms polynomialTangent_fst
#print axioms rationalTangentLift_fst
#print axioms directionalD_add
#print axioms directionalD_mul
#print axioms directionalD_constant
#print axioms directionalD_coord
end M3Integration
