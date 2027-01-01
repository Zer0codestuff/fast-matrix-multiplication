import SymbolicPivotDet
import Mathlib.Tactic.LinearCombination


/- SOURCE R09ZeroRankCore.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K I J:Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The determinant identity remains valid with repeated rows or columns,
so no injectivity premises on the indices are necessary. -/
theorem rank_two_minor_zero (M:Matrix I J K) (h:M.rank≤2)
    (r s i:I) (c d j:J):
    (M r c*M s d-M r d*M s c)*M i j-
      (M r j*M s d-M r d*M s j)*M i c-
      (M r c*M s j-M r j*M s c)*M i d=0:=by
  let B:=M.submatrix ![r,s,i] ![c,d,j]
  have hd:B.det=0:=by
    by_contra hn
    have he:B⁻¹*B=1:=Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn)
    have hr:=Matrix.rank_mul_le_right B⁻¹ B
    rw [he,Matrix.rank_one,Fintype.card_fin] at hr
    have hh:=Matrix.rank_submatrix_le_of_finite_width M (![r,s,i]:Fin 3→I) (![c,d,j]:Fin 3→J)
    change B.rank≤M.rank at hh
    omega
  rw [Matrix.det_fin_three] at hd
  change M r c*M s d*M i j - M r c*M s j*M i d - M r d*M s c*M i j + M r d*M s j*M i c + M r j*M s c*M i d - M r j*M s d*M i c=0 at hd
  linear_combination hd

theorem rank_two_span_pair (M:Matrix I J K) (h:M.rank≤2)
    (r s:I) (c d:J) (hn:M r c*M s d-M r d*M s c≠0):
    ∀j,∃u t:K,∀i,M i j=u*M i c+t*M i d:=by
  intro j
  refine ⟨(M r j*M s d-M r d*M s j)/(M r c*M s d-M r d*M s c),
    (M r c*M s j-M r j*M s c)/(M r c*M s d-M r d*M s c),?_⟩
  intro i
  have hh:=rank_two_minor_zero M h r s i c d j
  apply mul_left_cancel₀ hn
  field_simp [hn]
  linear_combination hh

theorem rank_one_minor_zero (M:Matrix I J K) (h:M.rank≤1)
    (r s:I) (c d:J):M r c*M s d-M r d*M s c=0:=by
  let B:=M.submatrix ![r,s] ![c,d]
  have hd:B.det=0:=by
    by_contra hn
    have he:B⁻¹*B=1:=Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn)
    have hr:=Matrix.rank_mul_le_right B⁻¹ B
    rw [he,Matrix.rank_one,Fintype.card_fin] at hr
    have hh:=Matrix.rank_submatrix_le_of_finite_width M (![r,s]:Fin 2→I) (![c,d]:Fin 2→J)
    change B.rank≤M.rank at hh
    omega
  rw [Matrix.det_fin_two] at hd
  exact hd
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.rank_two_minor_zero
#print axioms M3Graph.R09Loc.rank_two_span_pair
#print axioms M3Graph.R09Loc.rank_one_minor_zero

/- SOURCE R09ZeroMatrix.lean -/
namespace M3Graph.R09Loc
open scoped Matrix
variable {K:Type*} [Field K]
/-- The zero-shear residual's slice in the transformed dual bases
(S0,S1,S2,e0,e1,e2). The native coefficient verification is separate. -/
def zeroMatrix (p q r a b c d e f:K):Matrix (Fin 6) (Fin 6) K:=
  let D:=d-e
  let E:=q*e-f
  !![0,0,0,E,-p*q*b+p*c-E,q*b-c;
     -r*E,(p*q-p-q+p*r-r+q*r+1)*b+(-p*q+p-p*r)*c+(q-1+r)*(e-f),(-p*r+r-q*r)*b+p*r*c-r*e+r*f,-E,(p-1+q)*b-p*c+e-f,-(p-1+q)*b+p*c-e+f;
     E,(-p*q+q-q*r)*b+p*q*c-q*e+q*f,q*r*b,0,-q*b,q*b;
     0,0,0,-D,p*a-p*b+D,-a+b;
     r*D,-p*r*a+(p-1+r)*b-p*c-r*d+e-f,r*(a-b),D,-p*a+b-d,a-b;
     -D,p*a+(-p+1-r)*b+p*c+D+f,-a+r*b,0,-b,b]

def ZeroRankClass (p q a b c d e f:K):Prop:=
  (b=0∧c=0∧e=0∧f=0) ∨
  (p=1∧c=0∧d=0∧e=0∧f=0) ∨
  (a=0∧c=b∧d=0∧e=0∧f=0) ∨
  (a=0∧p*c=(p-1)*b∧d=0∧e=0∧f=0) ∨
  (q=1∧a=0∧b=0∧c=0∧d=e∧f=e)

theorem zeroMatrix_span (p q r a b c d e f:K)
    (h:(zeroMatrix p q r a b c d e f).rank≤2)
    (hn:d-e≠0∨q*e-f≠0):∀j,∃u t:K,∀i,
      zeroMatrix p q r a b c d e f i j=u*zeroMatrix p q r a b c d e f i 0+t*zeroMatrix p q r a b c d e f i 3:=by
  rcases hn with hd|he
  · apply rank_two_span_pair _ h 3 5 0 3
    simp [zeroMatrix, -sub_eq_zero, hd]
    exact sub_ne_zero.mpr ((sub_ne_zero.mp hd).symm)
  · apply rank_two_span_pair _ h 0 2 0 3
    simp [zeroMatrix, he]
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroMatrix_span

/- SOURCE R09ZeroRankDE.lean -/
namespace M3Graph.R09Loc
open scoped Matrix
variable {K:Type*} [Field K]
private theorem rightCancel {x y k:K} (hk:k≠0) (h:x*k=y*k):x=y:=by
  apply mul_left_cancel₀ hk
  simpa [mul_comm] using h

/-- The nonzero D,E case is impossible in every characteristic. -/
theorem zeroRank_DE_both (p q r a b c d e f:K) (hp:p≠0) (hq:q≠0) (hr:r≠0)
    (h:(zeroMatrix p q r a b c d e f).rank≤2) (hD:d-e≠0) (hE:q*e-f≠0):False:=by
  have hspan:=zeroMatrix_span p q r a b c d e f h (Or.inl hD)
  obtain ⟨u,t,h5⟩:=hspan 5
  obtain ⟨v,k,h2⟩:=hspan 2
  obtain ⟨m,n,h4⟩:=hspan 4
  obtain ⟨s,l,h1⟩:=hspan 1
  have h50:q*b-c=t*(q*e-f):=by simpa [zeroMatrix] using h5 0
  have h53:-a+b=t*(-(d-e)):=by simpa [zeroMatrix] using h5 3
  have h52:q*b=u*(q*e-f):=by simpa [zeroMatrix] using h5 2
  have h55:b=u*(-(d-e)):=by simpa [zeroMatrix] using h5 5
  have h20:0=k*(q*e-f):=by simpa [zeroMatrix] using h2 0
  have hk:k=0:=rightCancel hE (by simpa using h20.symm)
  have h22:q*r*b=v*(q*e-f):=by simpa [zeroMatrix] using h2 2
  have h25:-a+r*b=v*(-(d-e)):=by simpa [zeroMatrix] using h2 5
  have hv:v=r*u:=rightCancel hE (by linear_combination r*h52-h22)
  have ha:a=0:=by linear_combination -h25+r*h55+(d-e)*hv
  have ht:t=u:=rightCancel hD (by linear_combination h53-h55+ha)
  have hc:c=0:=by linear_combination h52-h50-(q*e-f)*ht
  have h24:r*(a-b)=v*(r*(d-e))+k*(d-e):=by simpa [zeroMatrix] using h2 4
  have h21:(-p*r+r-q*r)*b+p*r*c-r*e+r*f=v*(-r*(q*e-f))+k*(-(q*e-f)):=by simpa [zeroMatrix] using h2 1
  have h51:-(p-1+q)*b+p*c-e+f=u*(-r*(q*e-f))+t*(-(q*e-f)):=by simpa [zeroMatrix] using h5 1
  have h40:-p*q*b+p*c-(q*e-f)=n*(q*e-f):=by simpa [zeroMatrix] using h4 0
  have h42:-q*b=m*(q*e-f):=by simpa [zeroMatrix] using h4 2
  have h44:-p*a+b-d=m*(r*(d-e))+n*(d-e):=by simpa [zeroMatrix] using h4 4
  have hm:m= -u:=rightCancel hE (by linear_combination -h52-h42)
  have hn:n= -p*u-1:=rightCancel hE (by linear_combination -h40-p*h52+p*hc)
  by_cases hb:b=0
  · have hu:u=0:=rightCancel hE (by linear_combination q*hb-h52)
    have heq:f=e:=by linear_combination h51+(p-1+q)*hb-p*hc-r*(q*e-f)*hu-(q*e-f)*(ht+hu)
    have he:e=0:=by
      rw [ha,hb,hm,hn,hu] at h44
      linear_combination -h44
    apply hE
    rw [heq,he]
    ring
  · have hr1:r=1:=by
      have hh:r*b*r=r*b:=by linear_combination h24-r*ha+r*(d-e)*hv+(d-e)*hk+r*r*h55
      apply rightCancel (mul_ne_zero hr hb)
      linear_combination hh
    subst r
    have heq:f-e=(p-1)*b:=by linear_combination h21-p*hc-(q*e-f)*hv-(q*e-f)*hk+h52
    have h10:0=l*(q*e-f):=by simpa [zeroMatrix] using h1 0
    have hl:l=0:=rightCancel hE (by simpa using h10.symm)
    have h12:(-p*q+q-q)*b+p*q*c-q*e+q*f=s*(q*e-f):=by simpa [zeroMatrix] using h1 2
    have hs:s= -u:=rightCancel hE (by linear_combination -h12+p*q*hc+q*heq-h52)
    have h15:p*a+(-p+1-1)*b+p*c+(d-e)+f=s*(-(d-e)):=by simpa [zeroMatrix] using h1 5
    have hdf:d-e+f=(p-1)*b:=by linear_combination h15-p*ha-p*hc-(d-e)*hs+h55
    have hd:d=0:=by linear_combination hdf-heq
    have hu:u≠0:=by intro hz;apply hb;simpa [hz] using h55
    have hf:f=0:=by
      apply rightCancel hu
      linear_combination h52-q*h55+q*u*hd
    have hDval:d-e=(p-1)*b:=by linear_combination hdf-hf
    apply hb
    rw [ha,hd,hm,hn] at h44
    linear_combination -h44+(p+1)*h55+hDval-(p*u+u+1)*hd

/-- With D nonzero and E zero, only the R pencil survives. -/
theorem zeroRank_D_only (p q r a b c d e f:K) (hq:q≠0)
    (h:(zeroMatrix p q r a b c d e f).rank≤2) (hD:d-e≠0) (hE:q*e-f=0):
    b=0∧c=0∧e=0∧f=0:=by
  have hspan:=zeroMatrix_span p q r a b c d e f h (Or.inl hD)
  obtain ⟨u,t,h5⟩:=hspan 5
  obtain ⟨m,n,h4⟩:=hspan 4
  have h52:q*b=0:=by simpa [zeroMatrix,hE] using h5 2
  have hb:= (mul_eq_zero.mp h52).resolve_left hq
  have hc:c=0:=by have hh:=h5 (0:Fin 6);simp [zeroMatrix,hE,hb] at hh;exact hh
  have h55:0=u*(-(d-e)):=by simpa [zeroMatrix,hb] using h5 5
  have hu:u=0:=rightCancel (neg_ne_zero.mpr hD) (by simpa using h55.symm)
  have heq:f=e:=by have hh:=h5 (1:Fin 6);simp [zeroMatrix,hb,hc,hE] at hh;linear_combination hh
  have h45:0=m*(-(d-e)):=by simpa [zeroMatrix,hb] using h4 5
  have hm:m=0:=rightCancel (neg_ne_zero.mpr hD) (by simpa using h45.symm)
  have h43:p*a+(d-e)=n*(-(d-e)):=by simpa [zeroMatrix,hb] using h4 3
  have h44:-p*a-d=n*(d-e):=by simpa [zeroMatrix,hb,hm] using h4 4
  have he:e=0:=by linear_combination -h43-h44
  exact ⟨hb,hc,he,heq.trans he⟩

/-- With E nonzero and D zero, no rank-two slice exists. -/
theorem zeroRank_E_only (p q r a b c d e f:K) (hp:p≠0) (hr:r≠0)
    (h:(zeroMatrix p q r a b c d e f).rank≤2) (hD:d-e=0) (hE:q*e-f≠0):False:=by
  have hspan:=zeroMatrix_span p q r a b c d e f h (Or.inr hE)
  obtain ⟨u,t,h5⟩:=hspan 5
  obtain ⟨v,k,h2⟩:=hspan 2
  obtain ⟨m,n,h4⟩:=hspan 4
  have hb:b=0:=by simpa [zeroMatrix,hD] using h5 5
  have ha:a=0:=by have hh:=h5 (3:Fin 6);simp [zeroMatrix,hD,hb] at hh;exact hh
  have h52:0=u*(q*e-f):=by simpa [zeroMatrix,hb] using h5 2
  have hu:u=0:=rightCancel hE (by simpa using h52.symm)
  have h22:0=v*(q*e-f):=by simpa [zeroMatrix,hb] using h2 2
  have hv:v=0:=rightCancel hE (by simpa using h22.symm)
  have h20:0=k*(q*e-f):=by simpa [zeroMatrix] using h2 0
  have hk:k=0:=rightCancel hE (by simpa using h20.symm)
  have h50:-c=t*(q*e-f):=by simpa [zeroMatrix,hb] using h5 0
  have h51:p*c-e+f=t*(-(q*e-f)):=by simpa [zeroMatrix,hb,hu] using h5 1
  have h21:p*r*c-r*e+r*f=0:=by simpa [zeroMatrix,hb,hv,hk] using h2 1
  have heq:p*c-e+f=0:=rightCancel hr (by linear_combination h21)
  have hc:c=0:=by linear_combination heq-h50-h51
  have hf:f=e:=by linear_combination heq-p*hc
  have h44:-d=0:=by simpa [zeroMatrix,ha,hb,hD] using h4 4
  have he:e=0:=by linear_combination -h44-hD
  apply hE
  rw [hf,he]
  ring
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroRank_DE_both
#print axioms M3Graph.R09Loc.zeroRank_D_only
#print axioms M3Graph.R09Loc.zeroRank_E_only

/- SOURCE R09ZeroQuotient.lean -/
namespace M3Graph.R09Loc
open scoped Matrix
variable {K:Type*} [Field K]
def rowQuot3 (M:Matrix (Fin 6) (Fin 6) K) (p:K) (i:Fin 6) : Fin 3→K:=![M i 1,M i 2,M i 4+p*M i 5]

theorem rowQuot3_minors (M:Matrix (Fin 6) (Fin 6) K) (p:K) (h:M.rank≤2)
    (ρ:Fin 6) (hρ:M ρ 5≠0) (h1:M ρ 1=0) (h2:M ρ 2=0) (h4:M ρ 4= -p*M ρ 5)
    (i j:Fin 6) (c d:Fin 3):rowQuot3 M p i c*rowQuot3 M p j d-rowQuot3 M p i d*rowQuot3 M p j c=0:=by
  have h12:=rank_two_minor_zero M h ρ i j 5 1 2
  have h14:=rank_two_minor_zero M h ρ i j 5 1 4
  have h24:=rank_two_minor_zero M h ρ i j 5 2 4
  rw [h1,h2] at h12
  rw [h1,h4] at h14
  rw [h2,h4] at h24
  apply mul_left_cancel₀ hρ
  fin_cases c <;>fin_cases d <;>simp [-mul_eq_zero, rowQuot3]
  · linear_combination h12
  · linear_combination h14
  · linear_combination -h12
  · linear_combination h24
  · linear_combination -h14
  · linear_combination -h24

def zeroQuot (p q r a b c e:K):Matrix (Fin 6) (Fin 3) K:=
  rowQuot3 (zeroMatrix p q r a b c e e (q*e)) p

theorem zeroQuot_minors (p q r a b c e:K)
    (h:(zeroMatrix p q r a b c e e (q*e)).rank≤2)
    (hn:q*b-c≠0∨b-a≠0) (i j:Fin 6) (k l:Fin 3):
    zeroQuot p q r a b c e i k*zeroQuot p q r a b c e j l-
      zeroQuot p q r a b c e i l*zeroQuot p q r a b c e j k=0:=by
  rcases hn with hF|hG
  · apply rowQuot3_minors _ _ h 0
    · simpa [zeroMatrix] using hF
    · simp [zeroMatrix]
    · simp [zeroMatrix]
    · simp [zeroMatrix];ring
  · apply rowQuot3_minors _ _ h 3
    · simpa [zeroMatrix,sub_eq_add_neg,add_comm] using hG
    · simp [zeroMatrix]
    · simp [zeroMatrix]
    · simp [zeroMatrix];ring

/-- The nondegenerate P quotient either belongs to R or to one of the
explicit two isolated rank-two directions. Only the necessary implication
is used here. -/
theorem zeroRank_quot_P_ne_one (p q r a b c e:K) (hp:p≠0) (hq:q≠0) (hr:r≠0)
    (hp1:p≠1)
    (h:(zeroMatrix p q r a b c e e (q*e)).rank≤2) (hn:q*b-c≠0∨b-a≠0):
    ZeroRankClass p q a b c e e (q*e):=by
  have H:=zeroQuot_minors p q r a b c e h hn
  have hp0:p-1≠0:=sub_ne_zero.mpr hp1
  by_cases hb:b=0
  · subst b
    by_cases ha:a=0
    · subst a
      have hc:c≠0:=by intro he;subst c;simp at hn
      have h24:=H 2 4 0 2
      have h21:=H 2 1 0 1
      simp [-mul_eq_zero, -sub_eq_zero, zeroQuot,rowQuot3,zeroMatrix] at h24 h21
      have hpc:p*c+(q-1)*e=0:=by
        by_cases he:e=0
        · subst e
          have hh:(q*(p*c))*(p*r*c)=0:=by linear_combination h21
          exact False.elim ((mul_ne_zero (mul_ne_zero hq (mul_ne_zero hp hc)) (mul_ne_zero (mul_ne_zero hp hr) hc)) hh)
        · have hh:q*(p*c+(q-1)*e)*e=0:=by linear_combination h24
          exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right he)).resolve_left hq
      have h54:=H 5 4 0 2
      simp [-mul_eq_zero, -sub_eq_zero, zeroQuot,rowQuot3,zeroMatrix] at h54
      have he:e*e=0:=by linear_combination h54-e*hpc
      have he0:e=0:= (mul_eq_zero.mp he).elim id id
      rw [he0] at hpc
      have hpc0:p*c=0:=by simpa using hpc
      exact False.elim (hc ((mul_eq_zero.mp hpc0).resolve_left hp))
    · have h45:=H 4 5 1 2
      simp [-mul_eq_zero, -sub_eq_zero, zeroQuot,rowQuot3,zeroMatrix] at h45
      have he0:a*e=0:=by linear_combination -h45
      have he:e=0:=(mul_eq_zero.mp he0).resolve_left ha
      subst e
      have h15:=H 1 5 1 2
      simp [-mul_eq_zero, -sub_eq_zero, zeroQuot,rowQuot3,zeroMatrix] at h15
      have hcc:(p-1)*p*a*c=0:=by linear_combination h15
      have hc:c=0:=(mul_eq_zero.mp hcc).resolve_left (mul_ne_zero (mul_ne_zero hp0 hp) ha)
      exact Or.inl ⟨rfl,hc,rfl,by simp⟩
  · have h25:=H 2 5 1 2
    simp [-mul_eq_zero, -sub_eq_zero, zeroQuot,rowQuot3,zeroMatrix] at h25
    have haz:q*(p-1)*b*a=0:=by linear_combination h25
    have ha:a=0:=(mul_eq_zero.mp haz).resolve_left (mul_ne_zero (mul_ne_zero hq hp0) hb)
    subst a
    have h45:=H 4 5 1 2
    simp [-mul_eq_zero, -sub_eq_zero, zeroQuot,rowQuot3,zeroMatrix] at h45
    have hez:r*b*e=0:=by linear_combination h45
    have he:e=0:=(mul_eq_zero.mp hez).resolve_left (mul_ne_zero hr hb)
    subst e
    have h12:=H 1 2 0 2
    simp [-mul_eq_zero, -sub_eq_zero, zeroQuot,rowQuot3,zeroMatrix] at h12
    have hh:p*q*(p-1)*(b-c)*((p-1)*b-p*c)=0:=by linear_combination -h12
    have hroot: (b-c)=0∨(p-1)*b-p*c=0:=by
      rcases mul_eq_zero.mp hh with h0|h1
      · exact Or.inl ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero hp hq) hp0))
      · exact Or.inr h1
    rcases hroot with h0|h1
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,(sub_eq_zero.mp h0).symm,rfl,rfl,by simp⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,(sub_eq_zero.mp h1).symm,rfl,rfl,by simp⟩)))

/-- P=1 permits the line L in addition to the R pencil and isolated ray. -/
theorem zeroRank_quot_P_one (q r a b c e:K) (hq:q≠0) (hr:r≠0)
    (h:(zeroMatrix 1 q r a b c e e (q*e)).rank≤2) (hn:q*b-c≠0∨b-a≠0):
    ZeroRankClass 1 q a b c e e (q*e):=by
  have H:=zeroQuot_minors 1 q r a b c e h hn
  have he:e=0:=by
    by_contra he
    have h24:=H 2 4 1 2
    simp [-mul_eq_zero, -sub_eq_zero, zeroQuot,rowQuot3,zeroMatrix] at h24
    have hbz:q*r*b*e=0:=by linear_combination -h24
    have hb:b=0:=(mul_eq_zero.mp ((mul_eq_zero.mp hbz).resolve_right he)).resolve_left (mul_ne_zero hq hr)
    subst b
    have h54:=H 5 4 1 2
    simp [-mul_eq_zero, -sub_eq_zero, zeroQuot,rowQuot3,zeroMatrix] at h54
    have haz:a*e=0:=by linear_combination -h54
    have ha:a=0:=(mul_eq_zero.mp haz).resolve_right he
    subst a
    have h14:=H 1 4 1 2
    simp [-mul_eq_zero, -sub_eq_zero, zeroQuot,rowQuot3,zeroMatrix] at h14
    have hcz:r*(c+(q-1)*e)*e=0:=by linear_combination h14
    have hc:c+(q-1)*e=0:=(mul_eq_zero.mp ((mul_eq_zero.mp hcz).resolve_right he)).resolve_left hr
    have h50:=H 5 4 0 2
    simp [-mul_eq_zero, -sub_eq_zero, zeroQuot,rowQuot3,zeroMatrix] at h50
    have hee:e*e=0:=by linear_combination h50-e*hc
    exact (mul_ne_zero he he) hee
  subst e
  have h25:=H 2 5 0 1
  have h21:=H 2 1 0 1
  simp [-mul_eq_zero, -sub_eq_zero, zeroQuot,rowQuot3,zeroMatrix] at h25 h21
  have hac:q*a*c=0:=by linear_combination -h25
  have hcc:q*r*c*(c-b)=0:=by linear_combination h21
  by_cases hc:c=0
  · exact Or.inr (Or.inl ⟨rfl,hc,rfl,rfl,by simp⟩)
  · have ha:a=0:=(mul_eq_zero.mp ((mul_eq_zero.mp hac).resolve_right hc)).resolve_left hq
    have hcb:c=b:=sub_eq_zero.mp ((mul_eq_zero.mp hcc).resolve_left (mul_ne_zero (mul_ne_zero hq hr) hc))
    exact Or.inr (Or.inr (Or.inl ⟨ha,hcb,rfl,rfl,by simp⟩))
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.rowQuot3_minors
#print axioms M3Graph.R09Loc.zeroRank_quot_P_ne_one
#print axioms M3Graph.R09Loc.zeroRank_quot_P_one

/- SOURCE R09ZeroRankClass.lean -/
namespace M3Graph.R09Loc
open scoped Matrix
variable {K:Type*} [Field K]
/-- The remaining stratum, D=E=F=G=0. -/
theorem zeroRank_all_zero (p q r b e:K) (hq:q≠0)
    (h:(zeroMatrix p q r b b (q*b) e e (q*e)).rank≤2):b=0∧(e=0∨q=1):=by
  let M:=zeroMatrix p q r b b (q*b) e e (q*e)
  have hb:b=0:=by
    by_contra hb
    have h254:=rank_two_minor_zero M h 2 5 4 2 5 4
    simp [-mul_eq_zero, -sub_eq_zero, M,zeroMatrix] at h254
    have hh:q*b*b*((p-1)*b+e)=0:=by linear_combination -h254
    have he: (p-1)*b+e=0:=(mul_eq_zero.mp hh).resolve_left (mul_ne_zero (mul_ne_zero hq hb) hb)
    have h251:=rank_two_minor_zero M h 2 5 4 2 5 1
    simp [-mul_eq_zero, -sub_eq_zero, M,zeroMatrix] at h251
    have hh':q*q*b*b*b=0:=by linear_combination -h251+q*b*b*(1-q-r)*he
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hq hq) hb) hb) hb) hh'
  refine ⟨hb,?_⟩
  by_cases he:e=0
  · exact Or.inl he
  · have h541:=rank_two_minor_zero M h 5 4 1 1 4 5
    simp [-mul_eq_zero, -sub_eq_zero, M,zeroMatrix,hb] at h541
    have hh:q*e*e*e*(q-1)=0:=by linear_combination h541
    exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hq he) he) he)))

/-- The exact zero-shear rank-two locus, expressed by its two pencils and
three possible isolated rays, without division or characteristic restrictions. -/
theorem zeroRankClass_of_rank_le_two (p q r a b c d e f:K) (hp:p≠0) (hq:q≠0) (hr:r≠0)
    (h:(zeroMatrix p q r a b c d e f).rank≤2):ZeroRankClass p q a b c d e f:=by
  by_cases hD:d-e=0
  · by_cases hE:q*e-f=0
    · have hd:d=e:=sub_eq_zero.mp hD
      have hf:f=q*e:=(sub_eq_zero.mp hE).symm
      subst d;subst f
      by_cases hFG:q*b-c≠0∨b-a≠0
      · by_cases hp1:p=1
        · subst p;exact zeroRank_quot_P_one q r a b c e hq hr h hFG
        · exact zeroRank_quot_P_ne_one p q r a b c e hp hq hr hp1 h hFG
      · push_neg at hFG
        have ha:a=b:=(sub_eq_zero.mp hFG.2).symm
        have hc:c=q*b:=(sub_eq_zero.mp hFG.1).symm
        subst a;subst c
        obtain ⟨hb,he|hq1⟩:=zeroRank_all_zero p q r b e hq h
        · subst b;subst e;exact Or.inl ⟨rfl,by simp,rfl,by simp⟩
        · subst b;subst q
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,by simp,rfl,by simp⟩)))
    · exact False.elim (zeroRank_E_only p q r a b c d e f hp hr h hD hE)
  · by_cases hE:q*e-f=0
    · exact Or.inl (zeroRank_D_only p q r a b c d e f hq h hD hE)
    · exact False.elim (zeroRank_DE_both p q r a b c d e f hp hq hr h hD hE)

/-- No nonzero slice of the zero-shear family has rank at most one. -/
theorem zeroRank_one_only_zero (p q r a b c d e f:K) (hp:p≠0) (hq:q≠0) (hr:r≠0)
    (h:(zeroMatrix p q r a b c d e f).rank≤1):a=0∧b=0∧c=0∧d=0∧e=0∧f=0:=by
  let M:=zeroMatrix p q r a b c d e f
  have H:=rank_one_minor_zero M h
  have hC:=zeroRankClass_of_rank_le_two p q r a b c d e f hp hq hr (h.trans (by decide))
  rcases hC with hR|hL|hB|hC|hZ
  · rcases hR with ⟨rfl,rfl,rfl,rfl⟩
    have hd0:=H 3 5 0 3
    simp [-mul_eq_zero, -sub_eq_zero, M,zeroMatrix] at hd0
    have hd:d*d=0:=by rw [hd0];ring
    have hd':d=0:=(mul_eq_zero.mp hd).elim id id
    subst d
    have ha0:=H 3 5 2 5
    simp [-mul_eq_zero, -sub_eq_zero, M,zeroMatrix] at ha0
    have ha:a*a=0:=by rw [ha0];ring
    exact ⟨(mul_eq_zero.mp ha).elim id id,rfl,rfl,rfl,rfl,rfl⟩
  · rcases hL with ⟨rfl,rfl,rfl,rfl,rfl⟩
    have hb0:=H 0 2 2 5
    simp [-mul_eq_zero, -sub_eq_zero, M,zeroMatrix] at hb0
    have hb:q*q*r*b*b=0:=by linear_combination hb0
    have hh:b*b=0:=by
      rcases mul_eq_zero.mp hb with hh|hh
      · rcases mul_eq_zero.mp hh with h0|h1
        · exact False.elim ((mul_ne_zero (mul_ne_zero hq hq) hr) h0)
        · simp [h1]
      · simp [hh]
    have hb':b=0:=(mul_eq_zero.mp hh).elim id id
    subst b
    have ha0:=H 3 5 2 5
    simp [-mul_eq_zero, -sub_eq_zero, M,zeroMatrix] at ha0
    have ha:a*a=0:=by rw [ha0];ring
    exact ⟨(mul_eq_zero.mp ha).elim id id,rfl,rfl,rfl,rfl,rfl⟩
  · rcases hB with ⟨ha,hc,hd,he,hf⟩
    subst a;subst c;subst d;subst e;subst f
    have hb0:=H 3 5 2 5
    simp [-mul_eq_zero, -sub_eq_zero, M,zeroMatrix] at hb0
    have hb:r*b*b=0:=by linear_combination hb0
    have hh:b=0:=by
      rcases mul_eq_zero.mp hb with h0|h1
      · exact (mul_eq_zero.mp h0).resolve_left hr
      · exact h1
    exact ⟨rfl,hh,hh,rfl,rfl,rfl⟩
  · rcases hC with ⟨ha,hc,hd,he,hf⟩
    subst a;subst d;subst e;subst f
    have hb0:=H 3 5 2 5
    simp [-mul_eq_zero, -sub_eq_zero, M,zeroMatrix] at hb0
    have hb:r*b*b=0:=by linear_combination hb0
    have hh:b=0:=by
      rcases mul_eq_zero.mp hb with h0|h1
      · exact (mul_eq_zero.mp h0).resolve_left hr
      · exact h1
    subst b
    have hc':p*c=0:=by simpa using hc
    exact ⟨rfl,rfl,(mul_eq_zero.mp hc').resolve_left hp,rfl,rfl,rfl⟩
  · rcases hZ with ⟨hq1,ha,hb,hc,hd,hf⟩
    subst q;subst a;subst b;subst c;subst d;subst f
    have he0:=H 5 4 1 4
    simp [-mul_eq_zero, -sub_eq_zero, M,zeroMatrix] at he0
    have he:e*e=0:=by rw [he0];ring
    have he':e=0:=(mul_eq_zero.mp he).elim id id
    exact ⟨rfl,rfl,rfl,he',he',he'⟩
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroRank_all_zero
#print axioms M3Graph.R09Loc.zeroRankClass_of_rank_le_two
#print axioms M3Graph.R09Loc.zeroRank_one_only_zero

/- SOURCE R09ZeroLine.lean -/
namespace M3Graph.R09Loc
open scoped Matrix
variable {K:Type*} [Field K]
abbrev Test6 (K:Type*):=Fin 6→K

def zeroClass (p q:K) (x:Test6 K):Prop:=ZeroRankClass p q (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
def lineR (x:Test6 K):Prop:=x 1=0∧x 2=0∧x 4=0∧x 5=0
def lineL (x:Test6 K):Prop:=x 2=0∧x 3=0∧x 4=0∧x 5=0
def rayB (p:K) (x:Test6 K):Prop:=x 0=0∧x 3=0∧x 4=0∧x 5=0∧(x 2=x 1∨p*x 2=(p-1)*x 1)
def rayZ (x:Test6 K):Prop:=x 0=0∧x 1=0∧x 2=0∧x 3=x 4∧x 5=x 4

theorem zeroClass_tail (p q:K) (x:Test6 K) (h:zeroClass p q x):x 5=x 4:=by
  rcases h with h|h|h|h|h
  · exact h.2.2.2.trans h.2.2.1.symm
  · exact h.2.2.2.2.trans h.2.2.2.1.symm
  · exact h.2.2.2.2.trans h.2.2.2.1.symm
  · exact h.2.2.2.2.trans h.2.2.2.1.symm
  · exact h.2.2.2.2.2

theorem zeroClass_Z (p q:K) (x:Test6 K) (h:zeroClass p q x) (h4:x 4≠0):rayZ x:=by
  rcases h with h|h|h|h|h
  · exact False.elim (h4 h.2.2.1)
  · exact False.elim (h4 h.2.2.2.1)
  · exact False.elim (h4 h.2.2.2.1)
  · exact False.elim (h4 h.2.2.2.1)
  · exact h.2

theorem zeroClass_nonZ (p q:K) (x:Test6 K) (h:zeroClass p q x) (h4:x 4=0):
    lineR x∨(p=1∧lineL x)∨rayB p x:=by
  rcases h with h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h.1,h.2⟩)
  · exact Or.inr (Or.inr ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,Or.inl h.2.1⟩)
  · exact Or.inr (Or.inr ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,Or.inr h.2.1⟩)
  · exact Or.inl ⟨h.2.2.1,h.2.2.2.1,h4,h.2.2.2.2.2.trans h4⟩

private theorem Z_proportional (x y:Test6 K) (hx:rayZ x) (hy:rayZ y) (hx4:x 4≠0):
    ∃lam:K,y=lam•x:=by
  refine ⟨y 4/x 4,?_⟩
  rcases hx with ⟨hx0,hx1,hx2,hx3,hx5⟩
  rcases hy with ⟨hy0,hy1,hy2,hy3,hy5⟩
  funext i
  fin_cases i <;>simp [Pi.smul_apply,smul_eq_mul,hx0,hx1,hx2,hx3,hx5,hy0,hy1,hy2,hy3,hy5,hx4]

private theorem Z_tail_for_pair (p q:K) (x y:Test6 K) (hx:zeroClass p q x) (hy:zeroClass p q y) (hz:zeroClass p q (x+y))
    (hxn:x≠0) (hyn:y≠0) (hind:∀lam:K,y≠lam•x):x 4=0∧y 4=0:=by
  have hz0:x 4≠0→False:=by
    intro hx4
    have hX:=zeroClass_Z p q x hx hx4
    by_cases hy4:y 4=0
    · have hsum:(x+y) 4≠0:=by simpa [Pi.add_apply,hy4] using hx4
      have hZ:=zeroClass_Z p q (x+y) hz hsum
      obtain ⟨lam,he⟩:=Z_proportional x (x+y) hX hZ hx4
      apply hind (lam-1)
      funext i
      have hh:=congrFun he i
      change x i+y i=lam*x i at hh
      change y i=(lam-1)*x i
      linear_combination hh
    · obtain ⟨lam,hlam⟩:=Z_proportional x y hX (zeroClass_Z p q y hy hy4) hx4
      exact hind lam hlam
  have hx4:x 4=0:=by by_contra hn;exact hz0 hn
  have hy4:y 4=0:=by
    by_contra hn
    have hsum:(x+y) 4≠0:=by simpa [Pi.add_apply,hx4] using hn
    obtain ⟨lam,he⟩:=Z_proportional y (x+y) (zeroClass_Z p q y hy hn) (zeroClass_Z p q (x+y) hz hsum) hn
    have hxzero:x=0:=by
      have h4:=congrFun he (4:Fin 6)
      have hlam:lam=1:=by
        apply mul_left_cancel₀ hn
        simpa [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx4,mul_comm] using h4.symm
      subst lam
      simpa using he
    exact hxn hxzero
  exact ⟨hx4,hy4⟩

private theorem B_nonzero_pivot (p:K) (hp:p≠0) (x:Test6 K) (h:rayB p x) (hn:x≠0):x 1≠0:=by
  intro h1
  have h2:x 2=0:=by
    rcases h.2.2.2.2 with he|he
    · exact he.trans h1
    · have he':p*x 2=0:=by simpa [h1] using he
      exact (mul_eq_zero.mp he').resolve_left hp
  apply hn
  funext i
  fin_cases i <;>simp [h.1,h1,h2,h.2.1,h.2.2.1,h.2.2.2.1]

private theorem B_proportional (p:K) (hp:p≠0) (x y:Test6 K) (hx:rayB p x) (hy:rayB p y) (hxn:x≠0)
    (he:(x 2=x 1∧y 2=y 1)∨(p*x 2=(p-1)*x 1∧p*y 2=(p-1)*y 1)):
    ∃lam:K,y=lam•x:=by
  have hx1:=B_nonzero_pivot p hp x hx hxn
  refine ⟨y 1/x 1,?_⟩
  funext i
  fin_cases i <;>simp [Pi.smul_apply,smul_eq_mul,hx.1,hy.1,hx.2.1,hy.2.1,hx.2.2.1,hy.2.2.1,hx.2.2.2.1,hy.2.2.2.1,hx1]
  rcases he with he|he
  · rw [he.1,he.2];field_simp
  · field_simp [hx1]
    apply mul_left_cancel₀ hp
    linear_combination (x 1)*he.2-(y 1)*he.1

/-- The projective rank-two locus has no collinear triple away from its
R and (only at P=1) L pencils. The input pair is exactly scaled so that
its third projective point is represented by x+y. -/
theorem zeroClass_three_collinear (p q:K) (hp:p≠0) (x y:Test6 K)
    (hx:zeroClass p q x) (hy:zeroClass p q y) (hz:zeroClass p q (x+y))
    (hxn:x≠0) (hyn:y≠0) (hind:∀lam:K,y≠lam•x):
    (lineR x∧lineR y)∨(p=1∧lineL x∧lineL y):=by
  obtain ⟨hx4,hy4⟩:=Z_tail_for_pair p q x y hx hy hz hxn hyn hind
  have hz4:(x+y) 4=0:=by simp [Pi.add_apply,hx4,hy4]
  have HX:=zeroClass_nonZ p q x hx hx4
  have HY:=zeroClass_nonZ p q y hy hy4
  have HZ:=zeroClass_nonZ p q (x+y) hz hz4
  by_cases hp1:p=1
  · subst p
    have basic (u:Test6 K) (hu:lineR u∨(1:K)=1∧lineL u∨rayB 1 u):
        lineR u∨lineL u∨(rayB 1 u∧u 2=u 1):=by
      rcases hu with hu|hu|hu
      · exact Or.inl hu
      · exact Or.inr (Or.inl hu.2)
      · rcases hu.2.2.2.2 with he|he
        · exact Or.inr (Or.inr ⟨hu,he⟩)
        · exact Or.inr (Or.inl ⟨by simpa using he,hu.2.1,hu.2.2.1,hu.2.2.2.1⟩)
    have HX:=basic x HX;have HY:=basic y HY;have HZ:=basic (x+y) HZ
    -- With c nonzero only B1 is possible; the two other pencils have c=0.
    have B_at_c (u:Test6 K) (hu:lineR u∨lineL u∨(rayB 1 u∧u 2=u 1)) (h:u 2≠0):rayB 1 u∧u 2=u 1:=by
      rcases hu with hR|hL|hB
      · exact False.elim (h hR.2.1)
      · exact False.elim (h hL.1)
      · exact hB
    have no_c : x 2=0∧y 2=0:=by
      by_cases hx2:x 2=0
      · refine ⟨hx2,?_⟩
        by_contra hy2
        have hY:=B_at_c y HY hy2
        have hZ:=B_at_c (x+y) HZ (by simpa [Pi.add_apply,hx2] using hy2)
        have hXzero:x=0:=by
          have h0:x 0=0:=by simpa [Pi.add_apply,hY.1.1] using hZ.1.1
          have h3:x 3=0:=by simpa [Pi.add_apply,hY.1.2.1] using hZ.1.2.1
          have h1:x 1=0:=by
            have hh:=hZ.2
            simp [Pi.add_apply,hx2,hY.2] at hh
            linear_combination hh
          funext i;fin_cases i <;>simp [h0,h1,hx2,h3,hx4,zeroClass_tail 1 q x hx,hx4]
        exact hxn hXzero
      · have hX:=B_at_c x HX hx2
        by_cases hy2:y 2=0
        · have hZ:=B_at_c (x+y) HZ (by simpa [Pi.add_apply,hy2] using hx2)
          have hYzero:y=0:=by
            have h0:y 0=0:=by simpa [Pi.add_apply,hX.1.1] using hZ.1.1
            have h3:y 3=0:=by simpa [Pi.add_apply,hX.1.2.1] using hZ.1.2.1
            have h1:y 1=0:=by
              have hh:=hZ.2
              simp [Pi.add_apply,hy2,hX.2] at hh
              linear_combination hh
            funext i;fin_cases i <;>simp [h0,h1,hy2,h3,hy4,zeroClass_tail 1 q y hy,hy4]
          exact False.elim (hyn hYzero)
        · have hY:=B_at_c y HY hy2
          obtain ⟨lam,hlam⟩:=B_proportional 1 one_ne_zero x y hX.1 hY.1 hxn (Or.inl ⟨hX.2,hY.2⟩)
          exact False.elim (hind lam hlam)
    have basic' (u:Test6 K) (hu:lineR u∨lineL u∨(rayB 1 u∧u 2=u 1)) (h:u 2=0):lineR u∨lineL u:=by
      rcases hu with hR|hL|hB
      · exact Or.inl hR
      · exact Or.inr hL
      · exact Or.inr ⟨h,hB.1.2.1,hB.1.2.2.1,hB.1.2.2.2.1⟩
    have HX':=basic' x HX no_c.1
    have HY':=basic' y HY no_c.2
    have HZ':=basic' (x+y) HZ (by simp [Pi.add_apply,no_c.1,no_c.2])
    rcases HX' with hX|hX <;>rcases HY' with hY|hY
    · exact Or.inl ⟨hX,hY⟩
    · rcases HZ' with hZ|hZ
      · exact Or.inl ⟨hX,⟨by simpa [Pi.add_apply,hX.1] using hZ.1,hY.1,hY.2.2.1,hY.2.2.2⟩⟩
      · exact Or.inr ⟨rfl,⟨hX.2.1,by simpa [Pi.add_apply,hY.2.1] using hZ.2.1,hX.2.2.1,hX.2.2.2⟩,hY⟩
    · rcases HZ' with hZ|hZ
      · exact Or.inl ⟨⟨by simpa [Pi.add_apply,hY.1] using hZ.1,hX.1,hX.2.2.1,hX.2.2.2⟩,hY⟩
      · exact Or.inr ⟨rfl,hX,⟨hY.2.1,by simpa [Pi.add_apply,hX.2.1] using hZ.2.1,hY.2.2.1,hY.2.2.2⟩⟩
    · exact Or.inr ⟨rfl,hX,hY⟩
  · have noL (u:Test6 K) (hu:lineR u∨(p=1∧lineL u)∨rayB p u):lineR u∨rayB p u:=by
      rcases hu with hR|hL|hB
      · exact Or.inl hR
      · exact False.elim (hp1 hL.1)
      · exact Or.inr hB
    have HX:=noL x HX;have HY:=noL y HY;have HZ:=noL (x+y) HZ
    rcases HX with hX|hX <;>rcases HY with hY|hY
    · exact Or.inl ⟨hX,hY⟩
    · have hY1:=B_nonzero_pivot p hp y hY hyn
      rcases HZ with hZ|hZ
      · exact False.elim (hY1 (by simpa [Pi.add_apply,hX.1] using hZ.1))
      · have hzero:x=0:=by
          have h0:x 0=0:=by simpa [Pi.add_apply,hY.1] using hZ.1
          have h3:x 3=0:=by simpa [Pi.add_apply,hY.2.1] using hZ.2.1
          funext i;fin_cases i <;>simp [h0,h3,hX.1,hX.2.1,hX.2.2.1,hX.2.2.2]
        exact False.elim (hxn hzero)
    · have hX1:=B_nonzero_pivot p hp x hX hxn
      rcases HZ with hZ|hZ
      · exact False.elim (hX1 (by simpa [Pi.add_apply,hY.1] using hZ.1))
      · have hzero:y=0:=by
          have h0:y 0=0:=by simpa [Pi.add_apply,hX.1] using hZ.1
          have h3:y 3=0:=by simpa [Pi.add_apply,hX.2.1] using hZ.2.1
          funext i;fin_cases i <;>simp [h0,h3,hY.1,hY.2.1,hY.2.2.1,hY.2.2.2]
        exact False.elim (hyn hzero)
    · have hX1:=B_nonzero_pivot p hp x hX hxn
      have hY1:=B_nonzero_pivot p hp y hY hyn
      have ZB:rayB p (x+y):=by
        rcases HZ with hZ|hZ
        · have he:y=(-1:K)•x:=by
            have h1:y 1= -x 1:=by have hh:=hZ.1; simp only [Pi.add_apply] at hh;linear_combination hh
            have h2:y 2= -x 2:=by have hh:=hZ.2.1;simp only [Pi.add_apply] at hh;linear_combination hh
            funext i;fin_cases i <;>simp [Pi.smul_apply,smul_eq_mul,h1,h2,hX.1,hY.1,hX.2.1,hY.2.1,hX.2.2.1,hY.2.2.1,hX.2.2.2.1,hY.2.2.2.1]
          exact False.elim (hind (-1) he)
        · exact hZ
      have he:(x 2=x 1∧y 2=y 1)∨(p*x 2=(p-1)*x 1∧p*y 2=(p-1)*y 1):=by
        rcases hX.2.2.2.2 with hx1|hx2 <;>rcases hY.2.2.2.2 with hy1|hy2
        · exact Or.inl ⟨hx1,hy1⟩
        · rcases ZB.2.2.2.2 with hz1|hz2
          · exact Or.inl ⟨hx1,by simp [Pi.add_apply] at hz1;linear_combination hz1-hx1⟩
          · exact Or.inr ⟨by simp [Pi.add_apply] at hz2;linear_combination hz2-hy2,hy2⟩
        · rcases ZB.2.2.2.2 with hz1|hz2
          · exact Or.inl ⟨by simp [Pi.add_apply] at hz1;linear_combination hz1-hy1,hy1⟩
          · exact Or.inr ⟨hx2,by simp [Pi.add_apply] at hz2;linear_combination hz2-hx2⟩
        · exact Or.inr ⟨hx2,hy2⟩
      obtain ⟨lam,hlam⟩:=B_proportional p hp x y hX hY hxn he
      exact False.elim (hind lam hlam)
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.zeroClass_three_collinear
