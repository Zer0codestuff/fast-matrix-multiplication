import ColoopTripleCore

/-! Native singleton contractions in the unscaled physical chart.
The three reverse-axis normalizations are encoded by one invariant
weighted row parameter, avoiding a separate chart-gauge proof. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem primaryCore_beta (u v w sU fU sV fV sW fW ρ ν σ:K):
    M3Foundation.TwoTriangle.beta
      (dyad ((w • primaryCore sW fW σ).col 2) ((u • primaryCore sU fU ρ).row 2))
      (v • primaryCore sV fV ν)=u*v*w*(1-sV*ρ-sW*ν):=by
  simp [M3Foundation.TwoTriangle.beta,M3Foundation.TwoTriangle.ev,Matrix.transpose_apply,Fintype.sum_prod_type,
    Fin.sum_univ_succ,primaryCore,Matrix.col,Matrix.row,Matrix.smul_apply,smul_eq_mul,dyad,Matrix.vecMulVec_apply] <;>ring

namespace ExactTriangleChart
namespace VColoopData
namespace BothUnitShape
namespace PrimaryTriple
variable {D:ExactTriangleChart K} {i:Fin 10} {P:D.VColoopData i} {S:P.BothUnitShape} {hmax:AtomBound6 (K:=K)} (E:S.PrimaryTriple hmax)

theorem beta_scalar (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):E.kappa*(1-D.C.x 4*E.rho-D.C.x 1*E.nu)=1:=by
  have h:=E.selector_beta_unit
  rw [←raw_beta_eq D.R] at h
  rw [E.coreU,E.coreV,E.coreW hx1 hr0,primaryCore_beta] at h
  exact h

theorem alpha_scalar (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):E.kappa*(1-D.C.x 2*E.sigma-D.C.x 4*E.rho)=1:=by
  have h:=E.selector_alpha_unit
  change D.R.rotate.rotate.beta (dyad ((D.R.V i).col 2) ((D.R.W i).row 2)) i=1 at h
  rw [←raw_beta_eq D.R.rotate.rotate] at h
  change M3Foundation.TwoTriangle.beta (dyad ((D.R.V i).col 2) ((D.R.W i).row 2)) (D.R.U i)=1 at h
  rw [E.coreU,E.coreV,E.coreW hx1 hr0,primaryCore_beta] at h
  simpa [kappa,mul_comm,mul_left_comm,mul_assoc] using h

theorem gamma_scalar (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):E.kappa*(1-D.C.x 1*E.nu-D.C.x 2*E.sigma)=1:=by
  have h:=E.selector_gamma_unit
  change D.R.rotate.beta (dyad ((D.R.U i).col 2) ((D.R.V i).row 2)) i=1 at h
  rw [←raw_beta_eq D.R.rotate] at h
  change M3Foundation.TwoTriangle.beta (dyad ((D.R.U i).col 2) ((D.R.V i).row 2)) (D.R.W i)=1 at h
  rw [E.coreU,E.coreV,E.coreW hx1 hr0,primaryCore_beta] at h
  simpa [kappa,mul_comm,mul_left_comm,mul_assoc] using h

theorem weighted_parameter (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):
    D.C.x 4*E.rho=D.C.x 1*E.nu∧D.C.x 4*E.rho=D.C.x 2*E.sigma:=by
  have hβ:=E.beta_scalar hx1 hr0
  have hα:=E.alpha_scalar hx1 hr0
  have hγ:=E.gamma_scalar hx1 hr0
  constructor
  · apply mul_left_cancel₀ E.kappa_ne
    linear_combination hγ-hα
  · apply mul_left_cancel₀ E.kappa_ne
    linear_combination hγ-hβ

end PrimaryTriple
end BothUnitShape
end VColoopData
end ExactTriangleChart
#print axioms primaryCore_beta
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.PrimaryTriple.weighted_parameter
end M3TwoTriangle
