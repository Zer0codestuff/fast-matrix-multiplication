import ColoopOwnedExact

/-! The other owned solo is determined directly by a native (2,1)
functional in the original chart. No change of physical scale. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def core21Probe : Mat3 K→ₗ[K]K where
  toFun M:=M 2 1
  map_add' A B:=rfl
  map_smul' c A:=rfl

theorem core21_native (s f z:K):
    nativeRowFactor (primaryLeft s) (primaryRow f z) core21Probe=
      dyad (![0,1,0]:Vec3 K) (primaryRow f z):=by
  ext p q
  change ((dyad (primaryLeft s) (basisE p)) 2 1) * primaryRow f z q = (![0,1,0]:Vec3 K) p * primaryRow f z q
  fin_cases p <;>simp [primaryLeft,basisE,dyad,Matrix.vecMulVec_apply]

theorem other_slot_algebra (s f ρ ν fV d A:K) (M:Mat3 K)
    (hρ:ρ≠0) (hz:s*ρ=1) (hd:ν*d= -ρ) (hA:A=(ρ-f)/ρ)
    (he:dyad (![0,1,0]:Vec3 K) (primaryRow fV ν)=
      A • dyad (![1,0,0]:Vec3 K) (![0,-fV,1]:Vec3 K)+
      (ν-fV) • M+ν • (oldMixedY+d • primaryCore s fV ν)+
      (ρ-f) • primaryCore s fV ν):
    (ν-fV) • M=dyad (![-1,1,f]:Vec3 K) (primaryRow fV ν):=by
  have ha:A=1-f*s:=by
    apply mul_right_cancel₀ hρ
    rw [hA,div_mul_cancel₀ _ hρ]
    linear_combination f*hz
  have hy:ν*d+ρ-f= -f:=by linear_combination hd
  have hsplit:ν • (oldMixedY+d • primaryCore s fV ν)+(ρ-f) • primaryCore s fV ν=
      ν • oldMixedY-f • primaryCore s fV ν:=by
    rw [smul_add,smul_smul,add_assoc,←add_smul]
    have hh:ν*d+(ρ-f)= -f:=by linear_combination hd
    rw [hh,neg_smul,sub_eq_add_neg]
  have h' : dyad (![0,1,0]:Vec3 K) (primaryRow fV ν)=
      (ν-fV) • M + dyad (![1,0,-f]:Vec3 K) (primaryRow fV ν):=by
    rw [show A • dyad (![1,0,0]:Vec3 K) (![0,-fV,1]:Vec3 K)+
      (ν-fV) • M+ν • (oldMixedY+d • primaryCore s fV ν)+(ρ-f) • primaryCore s fV ν =
      (ν-fV) • M+(A • dyad (![1,0,0]:Vec3 K) (![0,-fV,1]:Vec3 K)+
      (ν • (oldMixedY+d • primaryCore s fV ν)+(ρ-f) • primaryCore s fV ν)) by abel,
      hsplit,primaryCore_decomp] at he
    rw [he]
    congr 1
    ext p q;fin_cases p <;>fin_cases q <;>
      simp [oldMixedY,primaryLeft,primaryRow,dyad,Matrix.vecMulVec_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,ha] <;>ring
  ext p q
  have hh:=congrFun (congrFun h' p) q
  fin_cases p <;>fin_cases q <;>
    simp [primaryRow,dyad,Matrix.vecMulVec_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at hh ⊢ <;>
    linear_combination -hh

namespace ExactTriangleChart
namespace VColoopData
namespace BothUnitShape
namespace PrimaryTriple
variable {D:ExactTriangleChart K} {i:Fin 10} {P:D.VColoopData i} {S:P.BothUnitShape} {hmax:AtomBound6 (K:=K)} (E:S.PrimaryTriple hmax)

theorem nu_sub_forward_ne : E.nu-D.C.x 0≠0:=by
  intro hz
  have h:=E.second.shape.primary_r1_ne E.second.reverseUnit E.second.firstRowUnit
  apply h
  change D.R.V i 2 1=0
  rw [E.coreV]
  change D.R.V i 2 2*(E.nu-D.C.x 0)=0
  rw [hz,mul_zero]

theorem rho_sub_forward_ne (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):
    E.rho-D.C.x 5≠0:=by
  intro hz
  apply S.primary_r1_ne hx1 hr0
  change D.R.U i 2 1=0
  rw [E.coreU]
  change D.R.U i 2 2*(E.rho-D.C.x 5)=0
  rw [hz,mul_zero]

theorem ownedV7_scaled (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):
    (E.nu-D.C.x 0) • D.C.V7=dyad (![-1,1,D.C.x 5]:Vec3 K) (primaryRow (D.C.x 0) E.nu):=by
  obtain ⟨c,hU⟩:=E.ownedU5_form hx1 hr0
  obtain ⟨d,hV⟩:=E.ownedV8_form
  have hcd:=E.owned_coeff_pair hr0 c d hU hV
  have hd:E.nu*d= -E.rho:=by rw [hcd.2];field_simp [E.nu_ne]
  have hu:=E.ownedU5_exact hx1 hr0
  have h5:core21Probe D.C.U5=(-(D.C.x 2*E.rho)⁻¹)*(E.rho-D.C.x 5):=by
    rw [hu,map_smul]
    change (-(D.C.x 2*E.rho)⁻¹)*((dyad (primaryLeft (D.C.x 2)) (primaryRow (D.C.x 5) E.rho)) 2 1)=_
    simp [primaryLeft,primaryRow,dyad,Matrix.vecMulVec_apply]
  have hA:(-D.C.x 2)*core21Probe D.C.U5=(E.rho-D.C.x 5)/E.rho:=by
    rw [h5]
    field_simp [E.x2_ne,E.rho_ne hr0]
    <;>ring
  have h:=E.nativeC_contraction core21Probe
  have hn:nativeRowFactor E.tU E.rV core21Probe=
      dyad (![0,1,0]:Vec3 K) (primaryRow (D.C.x 0) E.nu):=core21_native _ _ _
  have h0:core21Probe (oldMixedY:Mat3 K)=0:=by
    change (oldMixedY:Mat3 K) 2 1=0
    simp [oldMixedY,dyad,Matrix.vecMulVec_apply]
  have h7:core21Probe (D.C.U 7)=1:=by
    change D.C.U 7 2 1=1
    simp [M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e1]
  have h8:core21Probe (D.C.U 8)=1:=by
    change D.C.U 8 2 1=1
    simp [M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh]
  have hc:core21Probe (primaryCore (D.C.x 2) (D.C.x 5) E.rho)=E.rho-D.C.x 5:=rfl
  rw [hn,h0,hA,h7,h8,hc,hV] at h
  simp only [mul_zero,zero_smul,zero_add,mul_one] at h
  exact other_slot_algebra _ _ _ _ _ _ _ D.C.V7 (E.rho_ne hr0)
    (E.weighted_parameter_one hx1 hr0) hd rfl h

end PrimaryTriple
end BothUnitShape
end VColoopData
end ExactTriangleChart
#print axioms core21_native
#print axioms other_slot_algebra
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.PrimaryTriple.nu_sub_forward_ne
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.PrimaryTriple.rho_sub_forward_ne
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.PrimaryTriple.ownedV7_scaled
end M3TwoTriangle
