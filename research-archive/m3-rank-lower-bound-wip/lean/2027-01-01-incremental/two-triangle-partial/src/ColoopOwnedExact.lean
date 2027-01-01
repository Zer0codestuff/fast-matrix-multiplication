import ColoopOwnedCoefficients

/-! Return the owned rank-one slots in the original physical scale.
This replaces the optional reverse-axis normalization without changing
any station or literal coefficient. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def primaryLeft (s:K):Vec3 K:=![-s,0,1]
def primaryRow (f z:K):Vec3 K:=![z,z-f,1]

theorem primaryCore_decomp (s f z:K):primaryCore s f z=dyad (primaryLeft s) (primaryRow f z)+(s*z) • oldMixedY:=by
  ext p q;fin_cases p <;>fin_cases q <;>simp [primaryCore,primaryLeft,primaryRow,oldMixedY,dyad,Matrix.vecMulVec_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;>ring

theorem owned_core_exact (M:Mat3 K) (s f z:K) (h:s*z≠0)
    (he:M=oldMixedY+(-(s*z)⁻¹) • primaryCore s f z):
    M=(-(s*z)⁻¹) • dyad (primaryLeft s) (primaryRow f z):=by
  rw [he,primaryCore_decomp,smul_add,smul_smul]
  have hs:-(s*z)⁻¹*(s*z)=(-1:K):=by rw [neg_mul,inv_mul_cancel₀ h]
  rw [hs,neg_one_smul]
  abel

namespace ExactTriangleChart
namespace VColoopData
namespace BothUnitShape
namespace PrimaryTriple
variable {D:ExactTriangleChart K} {i:Fin 10} {P:D.VColoopData i} {S:P.BothUnitShape} {hmax:AtomBound6 (K:=K)} (E:S.PrimaryTriple hmax)

theorem ownedU5_exact (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):
    D.C.U5=(-(D.C.x 2*E.rho)⁻¹) • dyad (primaryLeft (D.C.x 2)) (primaryRow (D.C.x 5) E.rho):=by
  obtain ⟨c,hU⟩:=E.ownedU5_form hx1 hr0
  obtain ⟨d,hV⟩:=E.ownedV8_form
  have hc:=(E.owned_coeff_pair hr0 c d hU hV).1
  rw [hc] at hU
  exact owned_core_exact _ _ _ _ (mul_ne_zero E.x2_ne (E.rho_ne hr0)) hU

theorem ownedV8_exact (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):
    D.C.V8=(-(D.C.x 4*E.nu)⁻¹) • dyad (primaryLeft (D.C.x 4)) (primaryRow (D.C.x 0) E.nu):=by
  obtain ⟨c,hU⟩:=E.ownedU5_form hx1 hr0
  obtain ⟨d,hV⟩:=E.ownedV8_form
  have hd:=(E.owned_coeff_pair hr0 c d hU hV).2
  have hz:=E.weighted_parameter_one hx1 hr0
  have hd':d= -(D.C.x 4*E.nu)⁻¹:=by
    rw [hd]
    field_simp [E.x4_ne,E.nu_ne]
    linear_combination -hz
  rw [hd'] at hV
  exact owned_core_exact _ _ _ _ (mul_ne_zero E.x4_ne E.nu_ne) hV

set_option maxHeartbeats 600000 in
theorem ownedW10_exact:
    D.C.W10=(-(D.C.x 1*E.sigma)⁻¹) • dyad (primaryLeft (D.C.x 1)) (primaryRow (D.C.x 3) E.sigma):=by
  obtain ⟨F⟩:=E.first.shape.primary_triple_exists hmax E.first.reverseUnit E.first.firstRowUnit
  exact F.ownedU5_exact E.first.reverseUnit E.first.firstRowUnit

end PrimaryTriple
end BothUnitShape
end VColoopData
end ExactTriangleChart
#print axioms primaryCore_decomp
#print axioms owned_core_exact
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.PrimaryTriple.ownedU5_exact
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.PrimaryTriple.ownedV8_exact
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.PrimaryTriple.ownedW10_exact
end M3TwoTriangle
