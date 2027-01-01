import ColoopCrossNormalized

/-! Triple-primary coloop: exact three normalized literal factors in
the original physical chart. The reverse shears are retained rather
than using a new diagonal gauge. All three native normalized selectors
remain the actual one-unknown tests. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def primaryCore (s f z:K):Mat3 K:=!![0,s*f,-s;0,0,0;z,z-f,1]

namespace ExactTriangleChart
namespace VColoopData
namespace BothUnitShape
variable {D:ExactTriangleChart K} {i:Fin 10} {P:D.VColoopData i} (S:P.BothUnitShape)

include S in
theorem primary_W_core (hmax:AtomBound6 (K:=K)) (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):
    D.R.W i=(D.R.W i 2 2) • primaryCore (D.C.x 1) (D.C.x 3) (D.R.W i 2 0/D.R.W i 2 2):=by
  have hw1:(D.R.W i).row 1=0:=S.primaryOutside_Wrow1_zero hx1 hr0 (Sum.inr i) (by simp [primaryOutside,oldKnownSet_inr_iff])
  have hw10:D.R.W i 1 0=0:=congrFun hw1 (0:Fin 3)
  have hw11:D.R.W i 1 1=0:=congrFun hw1 (1:Fin 3)
  have hw12:D.R.W i 1 2=0:=congrFun hw1 (2:Fin 3)
  have hw00:D.R.W i 0 0=0:=by rw [(D.residual_W_constraints i).1,hw10,neg_zero]
  obtain ⟨h01,h02⟩:=S.primary_W_row0_formula hx1 hr0
  have h21:=S.primary_cross_row_relation hmax hx1 hr0
  have h21':D.R.W i 2 1=D.R.W i 2 0-D.C.x 3*D.R.W i 2 2:=by linear_combination h21
  have h01':D.R.W i 0 1=D.C.x 1*D.C.x 3*D.R.W i 2 2:=by rw [h01,h21'];ring
  have h22:D.R.W i 2 2≠0:=S.t2
  ext p q;fin_cases p <;>fin_cases q <;>simp [primaryCore,Matrix.smul_apply,smul_eq_mul,hw00,hw10,hw11,hw12,h01',h02,h21'] <;>field_simp [h22] <;>ring

structure PrimaryTriple (hmax:AtomBound6 (K:=K)) where
  first:S.CrossPrimary hmax
  second:first.shape.CrossPrimary hmax

theorem primary_triple_exists (hmax:AtomBound6 (K:=K)) (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):Nonempty (S.PrimaryTriple hmax):=by
  obtain ⟨F⟩:=S.cross_primary hmax hx1 hr0
  obtain ⟨G⟩:=F.shape.cross_primary hmax F.reverseUnit F.firstRowUnit
  exact ⟨⟨F,G⟩⟩

namespace PrimaryTriple
variable {S} {hmax:AtomBound6 (K:=K)} (E:S.PrimaryTriple hmax)

def rho (_E:S.PrimaryTriple hmax):K:=D.R.U i 2 0/D.R.U i 2 2
def nu (_E:S.PrimaryTriple hmax):K:=D.R.V i 2 0/D.R.V i 2 2
def sigma (_E:S.PrimaryTriple hmax):K:=D.R.W i 2 0/D.R.W i 2 2
def kappa (_E:S.PrimaryTriple hmax):K:=D.R.U i 2 2*D.R.V i 2 2*D.R.W i 2 2

include E in
theorem U22_ne:D.R.U i 2 2≠0:=E.second.shape.t2
include E in
theorem V22_ne:D.R.V i 2 2≠0:=E.first.shape.t2
include E in
theorem W22_ne:D.R.W i 2 2≠0:=S.t2
include E in
theorem x2_ne:D.C.x 2≠0:=E.second.reverseUnit
include E in
theorem x4_ne:D.C.x 4≠0:=E.first.reverseUnit

theorem rho_ne (hr0:P.cRight 0≠0):E.rho≠0:=div_ne_zero hr0 E.U22_ne
theorem nu_ne:E.nu≠0:=div_ne_zero E.second.firstRowUnit E.V22_ne
theorem sigma_ne:E.sigma≠0:=div_ne_zero E.first.firstRowUnit E.W22_ne

theorem kappa_ne:E.kappa≠0:=mul_ne_zero (mul_ne_zero E.U22_ne E.V22_ne) E.W22_ne

theorem coreU:D.R.U i=(D.R.U i 2 2) • primaryCore (D.C.x 2) (D.C.x 5) E.rho:=
  E.second.shape.primary_W_core hmax E.second.reverseUnit E.second.firstRowUnit

theorem coreV:D.R.V i=(D.R.V i 2 2) • primaryCore (D.C.x 4) (D.C.x 0) E.nu:=
  E.first.shape.primary_W_core hmax E.first.reverseUnit E.first.firstRowUnit

theorem coreW (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):D.R.W i=(D.R.W i 2 2) • primaryCore (D.C.x 1) (D.C.x 3) E.sigma:=
  S.primary_W_core hmax hx1 hr0

include E in
theorem selector_beta_unit:D.R.beta (dyad ((D.R.W i).col 2) ((D.R.U i).row 2)) i=1:=by
  have h:=P.beta_eval i
  simpa [P.outer] using h

include E in
theorem selector_alpha_unit:D.R.alpha (dyad ((D.R.V i).col 2) ((D.R.W i).row 2)) i=1:=by
  have h:=E.first.next.beta_eval i
  rw [E.first.next.outer,if_pos rfl] at h
  exact h

include E in
theorem selector_gamma_unit:D.R.gamma (dyad ((D.R.U i).col 2) ((D.R.V i).row 2)) i=1:=by
  have h:=E.second.next.beta_eval i
  rw [E.second.next.outer,if_pos rfl] at h
  exact h

end PrimaryTriple
end BothUnitShape
end VColoopData
end ExactTriangleChart
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.primary_W_core
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.primary_triple_exists
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.PrimaryTriple.coreU
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.PrimaryTriple.selector_alpha_unit
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.PrimaryTriple.selector_gamma_unit
end M3TwoTriangle
