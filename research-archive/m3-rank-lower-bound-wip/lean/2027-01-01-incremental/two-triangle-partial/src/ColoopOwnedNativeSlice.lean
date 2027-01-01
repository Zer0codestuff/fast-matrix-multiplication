import ColoopOwnedForms

/-! Exact native C-coloop slice in the original reverse-axis scale.
All known coefficient values, including the two killed owned solos,
are literal. The single residual coefficient cancels precisely the
two nonzero physical factor scales. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem nativeRowFactor_sum {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (a r:Vec3 K) (f:Mat3 K→ₗ[K]K):
    nativeRowFactor a r f=∑j:I,(T.gamma (dyad a r) j*f (T.U j)) • T.V j:=by
  classical
  apply native_pure_dual_identity h a r Finset.univ ∅
  · simp
  · apply Submodule.span_le.mpr
    rintro M ⟨j,rfl⟩
    exact False.elim (Finset.notMem_empty j.val j.property)

namespace ExactTriangleChart
namespace VColoopData
namespace BothUnitShape
namespace PrimaryTriple
variable {D:ExactTriangleChart K} {i:Fin 10} {P:D.VColoopData i} {S:P.BothUnitShape} {hmax:AtomBound6 (K:=K)} (E:S.PrimaryTriple hmax)

def tU (_E:S.PrimaryTriple hmax):Vec3 K:=![-D.C.x 2,0,1]
def rV:Vec3 K:=![E.nu,E.nu-D.C.x 0,1]
def nativeC:Mat3 K:=dyad E.tU E.rV
def Cscale (_E:S.PrimaryTriple hmax):K:=D.R.U i 2 2*D.R.V i 2 2

theorem Cscale_ne:E.Cscale≠0:=mul_ne_zero E.U22_ne E.V22_ne

theorem Cselector_eq:E.second.next.B.val=E.Cscale • E.nativeC:=by
  rw [E.second.next.outer]
  change dyad ((D.R.U i).col 2) ((D.R.V i).row 2)=_
  rw [E.coreU,E.coreV]
  ext p q;fin_cases p <;>fin_cases q <;>simp [tU,rV,nativeC,Cscale,primaryCore,dyad,Matrix.col,Matrix.row,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply] <;>ring

theorem residual_gamma_native (j:Fin 10):D.R.gamma E.nativeC j=if j=i then E.Cscale⁻¹ else 0:=by
  classical
  have hh:=E.second.next.beta_eval j
  change D.R.gamma E.second.next.B.val j=if j=i then 1 else 0 at hh
  rw [E.Cselector_eq] at hh
  change D.R.gammaLin (E.Cscale • E.nativeC) j=_ at hh
  rw [map_smul] at hh
  change E.Cscale*D.R.gamma E.nativeC j=_ at hh
  apply mul_left_cancel₀ E.Cscale_ne
  rw [hh]
  by_cases hj:j=i <;>simp [hj,E.Cscale_ne]

theorem native_gamma9_zero:(D.C.extend D.R).gamma E.nativeC (Sum.inl 9)=0:=by
  have h:=LinearMap.mem_ker.mp E.second.next.B.property.1
  change (D.C.extend D.R).gamma E.second.next.B.val (Sum.inl 9)=0 at h
  rw [E.Cselector_eq] at h
  change (D.C.extend D.R).gammaLin (E.Cscale • E.nativeC) (Sum.inl 9)=0 at h
  rw [map_smul] at h
  change E.Cscale*(D.C.extend D.R).gamma E.nativeC (Sum.inl 9)=0 at h
  exact (mul_eq_zero.mp h).resolve_left E.Cscale_ne

theorem native_gamma10_zero:(D.C.extend D.R).gamma E.nativeC (Sum.inl 10)=0:=by
  have h:=LinearMap.mem_ker.mp E.second.next.B.property.2
  change (D.C.extend D.R).gamma E.second.next.B.val (Sum.inl 10)=0 at h
  rw [E.Cselector_eq] at h
  change (D.C.extend D.R).gammaLin (E.Cscale • E.nativeC) (Sum.inl 10)=0 at h
  rw [map_smul] at h
  change E.Cscale*(D.C.extend D.R).gamma E.nativeC (Sum.inl 10)=0 at h
  exact (mul_eq_zero.mp h).resolve_left E.Cscale_ne

theorem known_gamma_native (j:Fin 11):
    (D.C.extend D.R).gamma E.nativeC (Sum.inl j)=(![-D.C.x 2*E.nu,0,0,0,0,-D.C.x 2,0,E.nu-D.C.x 0,E.nu,0,0]:Fin 11→K) j:=by
  fin_cases j
  all_goals first
  | exact E.native_gamma9_zero
  | exact E.native_gamma10_zero
  | simp [nativeC,tU,rV,MatrixTape.gamma,M3Foundation.TwoTriangle.Chart.extend,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply,Fin.sum_univ_succ] <;>ring

theorem nativeC_contraction (f:Mat3 K→ₗ[K]K):nativeRowFactor E.tU E.rV f=
      ((-D.C.x 2*E.nu)*f oldMixedY) • oldMixedY+
      ((-D.C.x 2)*f D.C.U5) • D.C.V 5+
      ((E.nu-D.C.x 0)*f (D.C.U 7)) • D.C.V7+
      (E.nu*f (D.C.U 8)) • D.C.V8+
      f (primaryCore (D.C.x 2) (D.C.x 5) E.rho) • primaryCore (D.C.x 4) (D.C.x 0) E.nu:=by
  classical
  have h:=nativeRowFactor_sum D.exact E.tU E.rV f
  rw [Fintype.sum_sum_type] at h
  change nativeRowFactor E.tU E.rV f=
      (∑j:Fin 11,((D.C.extend D.R).gamma E.nativeC (Sum.inl j)*f (D.C.U j)) • D.C.V j)+
      (∑j:Fin 10,(D.R.gamma E.nativeC j*f (D.R.U j)) • D.R.V j) at h
  simp_rw [E.known_gamma_native,E.residual_gamma_native] at h
  have hres:(∑j:Fin 10,((if j=i then E.Cscale⁻¹ else 0)*f (D.R.U j)) • D.R.V j)=
      f (primaryCore (D.C.x 2) (D.C.x 5) E.rho) • primaryCore (D.C.x 4) (D.C.x 0) E.nu:=by
    calc
      _=(E.Cscale⁻¹*f (D.R.U i)) • D.R.V i:=by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j hj hji;rw [if_neg hji,zero_mul,zero_smul]
        · simp
      _=_:=by
        rw [E.coreU,E.coreV,map_smul,smul_eq_mul,smul_smul]
        congr 1
        dsimp [Cscale]
        field_simp [E.U22_ne,E.V22_ne]
  rw [hres] at h
  simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,zero_mul,zero_smul,add_zero,zero_add] at h
  change nativeRowFactor E.tU E.rV f=_ at h
  calc
    _=_:=h
    _=_:=by
      simp only [Fin.sum_univ_zero, add_zero, zero_add]
      change (((-D.C.x 2*E.nu)*f oldMixedY) • oldMixedY +
        (((-D.C.x 2)*f D.C.U5) • D.C.V 5 +
        (((E.nu-D.C.x 0)*f (D.C.U 7)) • D.C.V7 +
        (E.nu*f (D.C.U 8)) • D.C.V8))) +
        f (primaryCore (D.C.x 2) (D.C.x 5) E.rho) • primaryCore (D.C.x 4) (D.C.x 0) E.nu = _
      abel

end PrimaryTriple
end BothUnitShape
end VColoopData
end ExactTriangleChart
#print axioms nativeRowFactor_sum
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.PrimaryTriple.Cselector_eq
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.PrimaryTriple.known_gamma_native
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.PrimaryTriple.nativeC_contraction
end M3TwoTriangle
