import HinvPrimitiveRankOne
import HinvWeightedHomogeneity

/-! The common fixed-kernel obstruction for the rank-five
independent restriction chart. If W=x T3-y T2=c k0, the entire
numerator N=[T2×T3; W×h] is divisible by c (degree three).
This only uses UFD gcd, not ideal-theoretic comaximality of x,y. -/
noncomputable section
namespace M3Integration
open Classical
open scoped Matrix BigOperators
variable {R:Type*} [CommRing R] [IsDomain R]

def polynomialCross3 (a b:Fin 3→R):Fin 3→R:=
  ![a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]

theorem cross3_coordinate_factor (a b:Fin 3→R) (c:R):
    polynomialCross3 a (c • b)=c • polynomialCross3 a b := by
  funext j
  fin_cases j <;> simp [polynomialCross3,Pi.smul_apply,smul_eq_mul] <;>ring

theorem cross3_coordinate_factor_left (a b:Fin 3→R) (c:R):
    polynomialCross3 (c • a) b=c • polynomialCross3 a b := by
  funext j
  fin_cases j <;> simp [polynomialCross3,Pi.smul_apply,smul_eq_mul] <;>ring

theorem cross3_common_kernel_factor [UniqueFactorizationMonoid R]
    (x y c:R) (hx:x≠0) (hy:y≠0)
    (hcop:∀r:R, r ∣ x → r ∣ y → IsUnit r)
    (h a b k:Fin 3→R) (hW:x • b-y • a=c • k):
    (∀j, c ∣ polynomialCross3 a b j)∧(∀j, c ∣ polynomialCross3 (x • b-y • a) h j) := by
  letI : StrongNormalizationMonoid R:=UniqueFactorizationMonoid.strongNormalizationMonoid
  letI : NormalizedGCDMonoid R:=UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  have hg:IsUnit (gcd x y):=hcop _ (gcd_dvd_left x y) (gcd_dvd_right x y)
  have heX:x • polynomialCross3 a b=c • polynomialCross3 a k:=by
    calc
      _=polynomialCross3 a (x • b-y • a):=by
        funext j;fin_cases j <;> simp [polynomialCross3,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] <;>ring
      _=polynomialCross3 a (c • k):=by rw [hW]
      _=_:=cross3_coordinate_factor a k c
  have heY:y • polynomialCross3 a b=c • polynomialCross3 b k:=by
    calc
      _=polynomialCross3 b (x • b-y • a):=by
        funext j;fin_cases j <;> simp [polynomialCross3,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] <;>ring
      _=polynomialCross3 b (c • k):=by rw [hW]
      _=_:=cross3_coordinate_factor b k c
  refine ⟨?_,?_⟩
  · intro j
    have hX:c∣x*polynomialCross3 a b j:=⟨polynomialCross3 a k j,congrFun heX j⟩
    have hY:c∣y*polynomialCross3 a b j:=⟨polynomialCross3 b k j,congrFun heY j⟩
    have hD:c∣gcd x y*polynomialCross3 a b j:=(dvd_gcd hX hY).trans (gcd_mul_right' _ _ _).dvd
    exact hg.dvd_mul_left.mp hD
  · intro j
    rw [hW,cross3_coordinate_factor_left]
    exact dvd_mul_right _ _

theorem cross3_dependent_restriction_factor
    (c:R) (h a b k:Fin 3→R) (hb:b=c • k):
    (∀j, c ∣ polynomialCross3 a b j)∧(∀j, c ∣ polynomialCross3 b h j) := by
  rw [hb,cross3_coordinate_factor,cross3_coordinate_factor_left]
  exact ⟨fun _=>dvd_mul_right _ _,fun _=>dvd_mul_right _ _⟩

set_option pp.fullNames true
#print axioms cross3_coordinate_factor
#print axioms cross3_coordinate_factor_left
#print axioms cross3_common_kernel_factor
#print axioms cross3_dependent_restriction_factor
end M3Integration
