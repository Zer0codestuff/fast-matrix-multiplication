import GalePairSelectors

/-! Elementary all-field two-dyad alternative on the physical X
corner line. Its (0,2) minor is the identity, so the determinant of
a normalized rank-one dyad plus t·D has only the two possible roots
t=0 and t=−trace. This replaces a generic projective line classification. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def minor02 (M:Mat3 K):K:=M 0 0*M 2 2-M 0 2*M 2 0
def trace02 (M:Mat3 K):K:=M 0 0+M 2 2

theorem minor02_scaled_dyad (c:K) (a b:Vec3 K):minor02 (c • dyad a b)=0:=by
  simp [minor02,dyad,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul] <;>ring

theorem minor02_affine_corner (M:Mat3 K) (t:K):
    minor02 (M+t • cornerD)=minor02 M+t*(t+trace02 M):=by
  simp [minor02,trace02,cornerD,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;>ring

theorem affine_corner_two_points (A M:Mat3 K) (hA:minor02 A=0) (hM:minor02 M=0)
    (hline:M-A∈K∙cornerD):M=A∨M=A+(-trace02 A) • cornerD:=by
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hline
  have he:M=A+t • cornerD:=by
    rw [ht]
    abel
  rw [he,minor02_affine_corner,hA,zero_add] at hM
  rcases mul_eq_zero.mp hM with ht0|ht1
  · left;rw [he,ht0,zero_smul,add_zero]
  · right
    have ht':t=-trace02 A:=by linear_combination ht1
    rw [he,ht']

theorem scaled_dyad_ratio_left (c:K) (a b:Vec3 K)
    (hc:c≠0) (ha:a 0≠0) (hb:b 0≠0):
    (c • dyad a b) 2 0/(c • dyad a b) 0 0=a 2/a 0:=by
  simp only [Matrix.smul_apply,dyad,Matrix.vecMulVec_apply,smul_eq_mul]
  field_simp [hc,ha,hb] <;>ring

theorem scaled_dyad_ratio_right (c:K) (a b:Vec3 K)
    (hc:c≠0) (ha:a 0≠0) (hb:b 0≠0):
    (c • dyad a b) 0 2/(c • dyad a b) 0 0=b 2/b 0:=by
  simp only [Matrix.smul_apply,dyad,Matrix.vecMulVec_apply,smul_eq_mul]
  field_simp [hc,ha,hb] <;>ring

theorem equal_scaled_dyad_ratios (c d:K) (a b a' b':Vec3 K)
    (hc:c≠0) (hd:d≠0) (ha:a 0≠0) (hb:b 0≠0) (ha':a' 0≠0) (hb':b' 0≠0)
    (he:c • dyad a b=d • dyad a' b'):
    a 2/a 0=a' 2/a' 0 ∧ b 2/b 0=b' 2/b' 0:=by
  constructor
  · rw [←scaled_dyad_ratio_left c a b hc ha hb,he,scaled_dyad_ratio_left d a' b' hd ha' hb']
  · rw [←scaled_dyad_ratio_right c a b hc ha hb,he,scaled_dyad_ratio_right d a' b' hd ha' hb']

#print axioms affine_corner_two_points
#print axioms equal_scaled_dyad_ratios
end M3TwoTriangle
