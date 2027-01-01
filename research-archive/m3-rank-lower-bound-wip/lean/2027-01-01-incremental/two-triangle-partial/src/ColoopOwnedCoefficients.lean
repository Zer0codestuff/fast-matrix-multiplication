import ColoopOwnedNativeSlice

/-! Native linear functional outside the new pointbank fixes the
owned-slot coefficients. Cyclic comparison makes the weighted row
parameter exactly one; the old reverse-axis scales never change. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def outsideCoreProbe (s:K):Mat3 K→ₗ[K]K where
  toFun M:=M 0 0+s*M 2 0
  map_add' A B:=by simp [Matrix.add_apply];ring
  map_smul' c A:=by simp [Matrix.smul_apply,smul_eq_mul];ring

theorem outsideCoreProbe_native (s:K) (r:Vec3 K):nativeRowFactor (![-s,0,1]:Vec3 K) r (outsideCoreProbe s)=0:=by
  ext p q
  simp [nativeRowFactor,outsideCoreProbe,dyad,Matrix.vecMulVec_apply] <;>ring

theorem outsideCoreProbe_Y (s:K):outsideCoreProbe s (oldMixedY:Mat3 K)=1:=by simp [outsideCoreProbe,oldMixedY,dyad,Matrix.vecMulVec_apply]

theorem outsideCoreProbe_core (s f z:K):outsideCoreProbe s (primaryCore s f z)=s*z:=by simp [outsideCoreProbe,primaryCore]

namespace ExactTriangleChart
namespace VColoopData
namespace BothUnitShape
namespace PrimaryTriple
variable {D:ExactTriangleChart K} {i:Fin 10} {P:D.VColoopData i} {S:P.BothUnitShape} {hmax:AtomBound6 (K:=K)} (E:S.PrimaryTriple hmax)

theorem owned_coeff_pair (hr0:P.cRight 0≠0) (c d:K)
    (hU:D.C.U5=oldMixedY+c • primaryCore (D.C.x 2) (D.C.x 5) E.rho)
    (hV:D.C.V8=oldMixedY+d • primaryCore (D.C.x 4) (D.C.x 0) E.nu):
    c= -(D.C.x 2*E.rho)⁻¹∧d= -E.rho/E.nu:=by
  let f:=outsideCoreProbe (D.C.x 2)
  have h:=E.nativeC_contraction f
  have hn:nativeRowFactor E.tU E.rV f=0:=outsideCoreProbe_native _ _
  have hy:f oldMixedY=1:=outsideCoreProbe_Y _
  have h7:f (D.C.U 7)=0:=by
    change (-D.C.x 2)*0+D.C.x 2*((1:K)*0)=0
    ring
  have h8:f (D.C.U 8)=D.C.x 2:=by
    change (0:K)*1+D.C.x 2*((1:K)*1)=D.C.x 2
    ring
  have hcore:f (primaryCore (D.C.x 2) (D.C.x 5) E.rho)=D.C.x 2*E.rho:=outsideCoreProbe_core _ _ _
  have h5:f D.C.U5=1+c*(D.C.x 2*E.rho):=by rw [hU,map_add,map_smul,hy,hcore,smul_eq_mul]
  have he:-(1+c*(D.C.x 2*E.rho)) • D.C.V 5+(E.nu*d+E.rho) • primaryCore (D.C.x 4) (D.C.x 0) E.nu=0:=by
    rw [hn,hy,h7,h8,hcore,h5,hV] at h
    ext p q
    have hh:=congrFun (congrFun h p) q
    simp [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at hh ⊢
    apply mul_left_cancel₀ E.x2_ne
    linear_combination -hh
  have hd:E.nu*d+E.rho=0:=by
    have hh:=congrFun (congrFun he (2:Fin 3)) (2:Fin 3)
    change -(1+c*(D.C.x 2*E.rho))*((0:K)*1)+(E.nu*d+E.rho)*1=0 at hh
    simpa only [zero_mul,mul_zero,zero_add,mul_one] using hh
  have hc:1+c*(D.C.x 2*E.rho)=0:=by
    rw [hd,zero_smul,add_zero] at he
    have hh:=congrFun (congrFun he (0:Fin 3)) (2:Fin 3)
    have he':-(1+c*(D.C.x 2*E.rho))=0:=by
      change -(1+c*(D.C.x 2*E.rho))*((1:K)*1)=0 at hh
      simpa only [one_mul,mul_one] using hh
    exact neg_eq_zero.mp he'
  have hcne:D.C.x 2*E.rho≠0:=mul_ne_zero E.x2_ne (E.rho_ne hr0)
  constructor
  · apply mul_right_cancel₀ hcne
    rw [neg_mul,inv_mul_cancel₀ hcne]
    linear_combination hc
  · apply mul_right_cancel₀ E.nu_ne
    field_simp [E.nu_ne]
    linear_combination hd

set_option maxHeartbeats 600000 in
theorem weighted_parameter_one (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):D.C.x 4*E.rho=1:=by
  obtain ⟨c,hU⟩:=E.ownedU5_form hx1 hr0
  obtain ⟨d,hV⟩:=E.ownedV8_form
  have he:= (E.owned_coeff_pair hr0 c d hU hV).2
  obtain ⟨F⟩:=E.second.shape.primary_triple_exists hmax E.second.reverseUnit E.second.firstRowUnit
  have hV':(E.first.shape.crossChart hmax).C.U5=oldMixedY+d • primaryCore ((E.first.shape.crossChart hmax).C.x 2) ((E.first.shape.crossChart hmax).C.x 5) F.rho:=hV
  obtain ⟨e,hW⟩:=F.ownedV8_form
  have he':d= -(D.C.x 4*E.nu)⁻¹:= (F.owned_coeff_pair E.second.firstRowUnit d e hV' hW).1
  rw [he] at he'
  have hne:D.C.x 4*E.nu≠0:=mul_ne_zero E.x4_ne E.nu_ne
  have h:=congrArg (fun z:K=>z*(D.C.x 4*E.nu)) he'
  rw [neg_mul,inv_mul_cancel₀ hne] at h
  field_simp [E.nu_ne] at h
  linear_combination -h

theorem weighted_kappa_neg_one (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):E.kappa= -1:=by
  have h1:=E.weighted_parameter_one hx1 hr0
  have h2: D.C.x 1*E.nu=1:= (E.weighted_parameter hx1 hr0).1.symm.trans h1
  have hβ:=E.beta_scalar hx1 hr0
  rw [h1,h2] at hβ
  linear_combination -hβ

end PrimaryTriple
end BothUnitShape
end VColoopData
end ExactTriangleChart
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.PrimaryTriple.owned_coeff_pair
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.PrimaryTriple.weighted_parameter_one
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.PrimaryTriple.weighted_kappa_neg_one
end M3TwoTriangle
