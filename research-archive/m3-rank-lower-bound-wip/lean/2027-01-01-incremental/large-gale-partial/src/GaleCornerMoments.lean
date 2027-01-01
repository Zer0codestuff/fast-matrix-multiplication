import GaleNormalizedSplit

/-! Exact subgroup moment extraction, separately for the X dyad
corner and the Y/K vector corners. Each projected coordinate can be
computed from the coefficients of either subgroup alone. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation
open scoped Matrix BigOperators
variable {K J:Type*} [Field K] [Fintype J] [DecidableEq J]

theorem two_group_X_moments (G:Finset J) (α lam:J→K) (hlam:∀i,lam i≠0)
    (A B:J→Vec3 K) (base:J) (t x:K)
    (hM:∀i,normDyad lam A B i=if i∈G then normDyad lam A B base+t • cornerD else normDyad lam A B base)
    (hz:∑ i:J,α i*lam i=0)
    (hX:(∑ i:J,α i • dyad (A i) (B i))=x • cornerD):
    x=t*∑ i∈G,α i*lam i∧x=(-t)*∑ i∈Finset.univ\G,α i*lam i:=by
  classical
  let r:J→K:=fun i=>normDyad lam A B i 0 0
  let w:J→K:=fun i=>α i*lam i
  let s:=normDyad lam A B base 0 0
  have hr:∀i:J,r i=if i∈G then s+t else s:=by
    intro i
    change normDyad lam A B i 0 0=_
    rw [hM i]
    by_cases hi:i∈G <;>simp [hi,s,cornerD,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have hsum:(∑ i:J,r i*w i)=x:=by
    calc
      _=∑ i:J,α i*(A i 0*B i 0):=by
        apply Finset.sum_congr rfl
        intro i hi
        rw [←normDyad_entry lam A B i (hlam i) 0 0]
        simp only [r,w];ring
      _=x:=by
        have h00:=congrArg (fun M:Mat3 K=>M 0 0) hX
        simpa [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,dyad,Matrix.vecMulVec_apply,cornerD] using h00
  have he:=two_group_weighted_both G w r s (s+t) hr hz
  rw [hsum] at he
  constructor
  · convert he.1 using 1 <;>ring
  · convert he.2 using 1 <;>ring

theorem two_group_vector_moments (G:Finset J) (α c:J→K) (A:J→Vec3 K)
    (hA:∀i,A i 0≠0) (s t y:K)
    (hr:∀i,A i 2/A i 0=if i∈G then t else s)
    (hy:(∑ i:J,(α i*c i) • A i)=y • (![0,0,1]:Vec3 K)):
    y=(t-s)*∑ i∈G,α i*c i*A i 0∧
      y=(s-t)*∑ i∈Finset.univ\G,α i*c i*A i 0:=by
  classical
  let r:J→K:=fun i=>A i 2/A i 0
  let w:J→K:=fun i=>α i*c i*A i 0
  have h0:∑ i:J,w i=0:=by
    have he:=congrFun hy (0:Fin 3)
    simpa [w,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he
  have hlast:∑ i:J,r i*w i=y:=by
    calc
      _=∑ i:J,α i*c i*A i 2:=by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [r,w]
        field_simp [hA i] <;>ring
      _=y:=by
        have he:=congrFun hy (2:Fin 3)
        simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he
  have hBoth:=two_group_weighted_both G w r s t hr h0
  rw [hlast] at hBoth
  exact hBoth

#print axioms two_group_X_moments
#print axioms two_group_vector_moments
end M3TwoTriangle
