import OddGrowthFlagFibre
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-! Any multiplier taking S to its one-dimensional extension R is
affine in the diagonal eigenvalue on the active power-chain fibres,
provided those fibres are more than the chain's R-length. -/
namespace M3CriticalFive
open scoped BigOperators Polynomial
open Polynomial
variable {K X:Type*} [Field K] [Fintype X]

theorem flagFibre_mul_const (t y f:X→K) (a b:K) (h:∀i,t i=a→y i=b) (n:ℕ):
    flagFibre t (y*(t^n*f)) a=(b*a^n)•flagFibre t f a:=by
  classical
  funext i
  by_cases hi:t i=a
  · simp [flagFibre,fiberSet,hi,h i hi,Pi.mul_apply,Pi.pow_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
  · simp [flagFibre,fiberSet,hi]

namespace GrowthFlag
variable {S R:Submodule K (X→K)} {t:X→K} (F:GrowthFlag S R t)

theorem multiplier_interpolation (y:X→K) (z:K→K)
    (hy:∀v∈S,y*v∈R) (hz:∀i,y i=z (t i)) (j:ℕ) (hj:j<F.d):
    ∃p:Polynomial K,p.natDegree≤F.d∧∀a∈F.activeValues,p.eval a=z a*a^j:=by
  classical
  let f:=F.seed
  have hSj:t^j*f∈S:=by
    have hmem:t^j*f∈powerSpan t F.seed F.d:=Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
    exact F.span_S.symm ▸ ((show powerSpan t F.seed F.d≤F.G⊔powerSpan t F.seed F.d from le_sup_right) hmem)
  have hR:=hy _ hSj
  rw [F.span_R] at hR
  obtain ⟨g,hg,u,hu,he⟩:=Submodule.mem_sup.mp hR
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun K).mp hu
  let p:Polynomial K:=∑ n:Fin (F.d+1),C (c n)*Polynomial.X^(n:ℕ)
  have hp:p.natDegree≤F.d:=by
    apply natDegree_sum_le_of_forall_le
    intro n _
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  refine ⟨p,hp,?_⟩
  intro a ha
  have hAct:=Finset.mem_filter.mp ha
  have hgF:=fiber_projection_stable F.G t F.invariant ⟨a,hAct.1⟩ g hg
  change flagFibre t g a∈F.G at hgF
  have hEq:flagFibre t g a + p.eval a • flagFibre t f a =
      (z a*a^j)•flagFibre t f a:=by
    have hh:=congrArg (flagFibre t · a) he
    rw [←hc] at hh
    change flagFibre t (g+∑ n:Fin (F.d+1),c n•(t^(n:ℕ)*f)) a=
      flagFibre t (y*(t^j*f)) a at hh
    rw [flagFibre_mul_const t y f a (z a) (fun i hi=>by rw [hz i,hi])] at hh
    unfold flagFibre at hh
    simp only [map_add,map_sum,map_smul] at hh
    change flagFibre t g a + ∑ n:Fin (F.d+1),c n•flagFibre t (t^(n:ℕ)*f) a=_ at hh
    simp_rw [flagFibre_power,smul_smul,←Finset.sum_smul] at hh
    simpa [p,flagFibre,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_pow] using hh
  have hkill:(z a*a^j-p.eval a)•flagFibre t f a∈F.G:=by
    rw [sub_smul,←hEq,add_sub_cancel_right]
    exact hgF
  by_contra hn
  have hn':z a*a^j-p.eval a≠0:=sub_ne_zero.mpr (Ne.symm hn)
  have hrec:=Submodule.smul_mem F.G (z a*a^j-p.eval a)⁻¹ hkill
  rw [smul_smul,inv_mul_cancel₀ hn',one_smul] at hrec
  exact hAct.2 hrec

theorem affine_multiplier_of_large_active (y:X→K) (z:K→K)
    (hy:∀v∈S,y*v∈R) (hz:∀i,y i=z (t i)) (hl:F.d+2≤F.activeValues.card):
    ∃b c:K,∀a∈F.activeValues,z a=b+c*a:=by
  classical
  obtain ⟨p,hp,he⟩:=F.multiplier_interpolation y z hy hz 0 F.d_pos
  simp only [pow_zero,mul_one] at he
  have hd:p.natDegree≤1:=by
    by_contra! hbig
    let j:=F.d+1-p.natDegree
    have hj:j<F.d:=by dsimp [j];omega
    obtain ⟨q,hq,hEq⟩:=F.multiplier_interpolation y z hy hz j hj
    have hpnz:p≠0:=by
      intro h;rw [h,natDegree_zero] at hbig;omega
    have hdeg:(Polynomial.X^j*p).natDegree=F.d+1:=by
      rw [natDegree_X_pow_mul j hpnz]
      dsimp [j]
      omega
    let r:=Polynomial.X^j*p-q
    have hr:r.natDegree≤F.d+1:=
      (natDegree_sub_le _ _).trans (by rw [hdeg];omega)
    have hzero:r=0:=Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
      r F.activeValues (by
        intro a ha
        simp [r,he a ha,hEq a ha,mul_comm]) (by omega)
    have hSame:Polynomial.X^j*p=q:=sub_eq_zero.mp hzero
    rw [hSame] at hdeg
    omega
  refine ⟨p.coeff 0,p.coeff 1,?_⟩
  intro a ha
  rw [←he a ha]
  have hpoly:p=C (p.coeff 0)+C (p.coeff 1)*Polynomial.X:=by
    ext n
    by_cases h0:n=0
    · simp [h0]
    by_cases h1:n=1
    · simp [h1]
    have hn:p.natDegree<n:=by omega
    rw [coeff_eq_zero_of_natDegree_lt hn]
    simp [Polynomial.coeff_C,Polynomial.coeff_X,h0,h1]
  conv_lhs=>rw [hpoly]
  simp
end GrowthFlag

#print axioms flagFibre_mul_const
#print axioms GrowthFlag.multiplier_interpolation
#print axioms GrowthFlag.affine_multiplier_of_large_active
end M3CriticalFive
