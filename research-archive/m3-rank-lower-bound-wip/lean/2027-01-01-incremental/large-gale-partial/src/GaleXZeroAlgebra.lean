import VGroupPureZ

/-! Elementary X=0 group algebra. Pair selectors make every normalized
outer dyad identical. If the common dyad vanishes, a nonzero first
coordinate on one side kills the other vector. Otherwise the relevant
projective ratios are common, even if the opposite first coordinate
is zero. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation
open scoped Matrix BigOperators
variable {K X J:Type*} [Field K] [Fintype J] [DecidableEq J]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem normDyad_eq_of_Xzero (α:X→ₗ[K](J→K)) (F:X→ₗ[K](Fin 3→K))
    (lam:J→K) (A B:J→Vec3 K)
    (hpair:∀i j:J,∃x:X,α x=Pi.single i (lam i)⁻¹-Pi.single j (lam j)⁻¹)
    (hX:∀x:X,(∑ i:J,α x i • dyad (A i) (B i))=F x 0 • cornerD)
    (hzero:∀x:X,F x 0=0) (i j:J):normDyad lam A B i=normDyad lam A B j:=by
  classical
  obtain ⟨x,hx⟩:=hpair i j
  have he:normDyad lam A B i-normDyad lam A B j=F x 0 • cornerD:=by
    rw [←hX x,hx]
    simp [normDyad,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib,Pi.single_apply,ite_smul]
  rw [hzero,zero_smul] at he
  exact sub_eq_zero.mp he

theorem normDyad_zero_left (lam:J→K) (A B:J→Vec3 K) (i:J)
    (hlam:lam i≠0) (hB:B i 0≠0) (hM:normDyad lam A B i=0):A i=0:=by
  funext p
  have he:=normDyad_entry lam A B i hlam p 0
  rw [hM,Matrix.zero_apply,mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right hB
theorem normDyad_zero_right (lam:J→K) (A B:J→Vec3 K) (i:J)
    (hlam:lam i≠0) (hA:A i 0≠0) (hM:normDyad lam A B i=0):B i=0:=by
  funext q
  have he:=normDyad_entry lam A B i hlam 0 q
  rw [hM,Matrix.zero_apply,mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hA

theorem scaled_dyad_ratio_left_at (c:K) (a b:Vec3 K) (q:Fin 3)
    (hc:c≠0) (ha:a 0≠0) (hb:b q≠0):
    (c • dyad a b) 2 q/(c • dyad a b) 0 q=a 2/a 0:=by
  simp only [Matrix.smul_apply,dyad,Matrix.vecMulVec_apply,smul_eq_mul]
  field_simp [hc,ha,hb] <;>ring
theorem scaled_dyad_ratio_right_at (c:K) (a b:Vec3 K) (p:Fin 3)
    (hc:c≠0) (ha:a p≠0) (hb:b 0≠0):
    (c • dyad a b) p 2/(c • dyad a b) p 0=b 2/b 0:=by
  simp only [Matrix.smul_apply,dyad,Matrix.vecMulVec_apply,smul_eq_mul]
  field_simp [hc,ha,hb] <;>ring

theorem equal_normDyad_left_ratio (lam:J→K) (A B:J→Vec3 K) (i j:J)
    (hi:lam i≠0) (hj:lam j≠0) (ha:A i 0≠0) (ha':A j 0≠0)
    (hM:normDyad lam A B j≠0) (he:normDyad lam A B i=normDyad lam A B j):
    A i 2/A i 0=A j 2/A j 0:=by
  have hb':B j≠0:=by intro hz;apply hM;simp [normDyad,hz,dyad]
  obtain ⟨q,hq⟩:=Function.ne_iff.mp hb'
  have hb:B i q≠0:=by
    intro hz
    have hh:=congrFun (congrFun he (0:Fin 3)) q
    simp [normDyad,dyad,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,hz,ha',hj] at hh
    exact hq hh
  rw [←scaled_dyad_ratio_left_at (lam i)⁻¹ (A i) (B i) q (inv_ne_zero hi) ha hb]
  change normDyad lam A B i 2 q/normDyad lam A B i 0 q=_
  rw [he]
  exact scaled_dyad_ratio_left_at _ _ _ q (inv_ne_zero hj) ha' hq

theorem equal_normDyad_right_ratio (lam:J→K) (A B:J→Vec3 K) (i j:J)
    (hi:lam i≠0) (hj:lam j≠0) (hb:B i 0≠0) (hb':B j 0≠0)
    (hM:normDyad lam A B j≠0) (he:normDyad lam A B i=normDyad lam A B j):
    B i 2/B i 0=B j 2/B j 0:=by
  have ha':A j≠0:=by intro hz;apply hM;simp [normDyad,hz,dyad]
  obtain ⟨p,hp⟩:=Function.ne_iff.mp ha'
  have ha:A i p≠0:=by
    intro hz
    have hh:=congrFun (congrFun he p) (0:Fin 3)
    simp [normDyad,dyad,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,hz,hb',hj] at hh
    exact hp hh
  rw [←scaled_dyad_ratio_right_at (lam i)⁻¹ (A i) (B i) p (inv_ne_zero hi) ha hb]
  change normDyad lam A B i p 2/normDyad lam A B i p 0=_
  rw [he]
  exact scaled_dyad_ratio_right_at _ _ _ p (inv_ne_zero hj) hp hb'

theorem vector_corner_zero_of_const_ratio (α c:J→K) (A:J→Vec3 K)
    (hA:∀i,A i 0≠0) (s y:K) (hRatio:∀i,A i 2/A i 0=s)
    (hY:(∑ i:J,(α i*c i) • A i)=y • (![0,0,1]:Vec3 K)):
    y=0:=by
  have he:=two_group_vector_moments Finset.univ α c A hA s s y
    (fun i=>by simpa using hRatio i) hY
  simpa using he.1

theorem vector_corner_zero_of_zero_vectors (α c:J→K) (A:J→Vec3 K)
    (hA:∀i,A i=0) (y:K)
    (hY:(∑ i:J,(α i*c i) • A i)=y • (![0,0,1]:Vec3 K)):
    y=0:=by
  have he:=congrFun hY (2:Fin 3)
  simpa [hA,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he.symm

#print axioms normDyad_eq_of_Xzero
#print axioms equal_normDyad_left_ratio
#print axioms equal_normDyad_right_ratio
#print axioms vector_corner_zero_of_const_ratio
end M3TwoTriangle
