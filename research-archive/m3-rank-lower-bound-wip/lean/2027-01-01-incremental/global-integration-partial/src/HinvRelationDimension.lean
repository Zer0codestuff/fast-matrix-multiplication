import HinvHomogeneousDimension
import HomogeneousFactor

/-! Count the independent homogeneous multiples of a quadratic relation
and a nondivisible cubic. The dimension method is valid over all fields. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
variable {K : Type*} [Field K]
variable {n : Nat}

def mvPolyMulLin (Q:MvPolynomial (Fin n) K) :
    MvPolynomial (Fin n) K→ₗ[K]MvPolynomial (Fin n) K where
  toFun p:=Q*p
  map_add' p q:=mul_add _ _ _
  map_smul' c p:=by rw [Algebra.smul_def,mul_left_comm,←Algebra.smul_def];rfl

theorem mvPolyMulLin_injective {Q:MvPolynomial (Fin n) K} (hQ:Q≠0) :
    Function.Injective (mvPolyMulLin Q) := by
  intro p q hpq
  exact mul_left_cancel₀ hQ hpq

def homogeneousMultiple (Q:MvPolynomial (Fin n) K) (d:Nat) :
    Submodule K (MvPolynomial (Fin n) K) :=
  (homogeneousSubmodule (Fin n) K d).map (mvPolyMulLin Q)

theorem homogeneousMultiple_dimension {Q:MvPolynomial (Fin n) K} (hQ:Q≠0) (d:Nat) :
    Module.finrank K (homogeneousMultiple Q d)=
      Module.finrank K (homogeneousSubmodule (Fin n) K d) :=
  (Submodule.equivMapOfInjective (mvPolyMulLin Q) (mvPolyMulLin_injective hQ) _).finrank_eq.symm

theorem homogeneousMultiple_le {Q:MvPolynomial (Fin n) K} {q d e:Nat}
    (hQ:Q.IsHomogeneous q) (hde:q+d=e) :
    homogeneousMultiple Q d≤homogeneousSubmodule (Fin n) K e := by
  rintro p ⟨f,hf,rfl⟩
  change (Q*f).IsHomogeneous e
  rw [←hde]
  exact hQ.mul hf

theorem homogeneousMultiple_inf_le {Q D:MvPolynomial (Fin n) K} {q d u v e:Nat}
    (hQ:Prime Q) (hD:D≠0) (hND:¬Q∣D)
    (hQdeg:Q.IsHomogeneous q) (hDdeg:D.IsHomogeneous d)
    (hdeg:u=d+e) (hdeg':v=q+e) :
    homogeneousMultiple Q u ⊓ homogeneousMultiple D v ≤ homogeneousMultiple (Q*D) e := by
  rintro p ⟨⟨a,ha,haeq⟩,⟨b,hb,hbeq⟩⟩
  change Q*a=p at haeq
  change D*b=p at hbeq
  by_cases hb0:b=0
  · have hp0:p=0:=by simpa [hb0] using hbeq.symm
    rw [hp0]
    exact Submodule.zero_mem _
  have hdiv:Q∣D*b:=⟨a,hbeq.trans haeq.symm⟩
  obtain ⟨z,hz⟩:Q∣b:=(hQ.dvd_mul.mp hdiv).resolve_left hND
  have hz0:z≠0:=by intro hz0;apply hb0; simp [hz,hz0]
  have hbel:b.IsHomogeneous v:=hb
  rw [hz] at hbel
  have hzHom: z.IsHomogeneous z.totalDegree :=
    (M3Atoms.homogeneous_factors hQ.ne_zero hz0 hbel).2
  have hqdeg:=hQdeg.totalDegree hQ.ne_zero
  have hbdeg:=hbel.totalDegree (mul_ne_zero hQ.ne_zero hz0)
  rw [totalDegree_mul_of_isDomain hQ.ne_zero hz0,hqdeg] at hbdeg
  have hze:z.totalDegree=e:=by omega
  rw [hze] at hzHom
  refine ⟨z,hzHom,?_⟩
  change Q*D*z=p
  rw [←hbeq,hz]
  ring

theorem homogeneousMultiple_finite (Q:MvPolynomial (Fin n) K) (d:Nat) :
    Module.Finite K (homogeneousMultiple Q d) := by
  letI:=homogeneous_finite (K:=K) n d
  unfold homogeneousMultiple
  infer_instance

theorem quadric_cubic_relation_dim {Q D:MvPolynomial (Fin 4) K}
    (hQ:Prime Q) (hD:D≠0) (hND:¬Q∣D)
    (hQdeg:Q.IsHomogeneous 2) (hDdeg:D.IsHomogeneous 3) :
    229≤Module.finrank K ↥(homogeneousMultiple Q 8 ⊔ homogeneousMultiple D 7) := by
  letI:=homogeneousMultiple_finite Q 8
  letI:=homogeneousMultiple_finite D 7
  letI:=homogeneousMultiple_finite (Q*D) 5
  have ⟨h10,h8,h7,h5⟩:=homogeneous_4_at_degrees (K:=K)
  have hq:=homogeneousMultiple_dimension hQ.ne_zero 8
  have hd:=homogeneousMultiple_dimension hD 7
  have hi:=Submodule.finrank_mono (homogeneousMultiple_inf_le hQ hD hND hQdeg hDdeg
    (u:=8) (v:=7) (e:=5) rfl rfl)
  have hqd:=homogeneousMultiple_dimension (mul_ne_zero hQ.ne_zero hD) 5
  have hs:=Submodule.finrank_sup_add_finrank_inf_eq (homogeneousMultiple Q 8) (homogeneousMultiple D 7)
  omega

set_option pp.fullNames true
#print axioms mvPolyMulLin_injective
#print axioms homogeneousMultiple_dimension
#print axioms homogeneousMultiple_le
#print axioms homogeneousMultiple_inf_le
#print axioms homogeneousMultiple_finite
#print axioms quadric_cubic_relation_dim
end M3Integration
