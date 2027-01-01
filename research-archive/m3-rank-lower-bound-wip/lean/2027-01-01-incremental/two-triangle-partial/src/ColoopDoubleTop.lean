import ColoopSelector

/-! The exact four homogeneous equations of an inactive-coloop
selector, retaining the mixed shear. In the both-unit case both
central coordinates must be units; the shifted top directions
follow without excluding any exceptional projective point. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
local notation "TFwd" => M3Foundation.TwoTriangle.forward
local notation "TRev" => M3Foundation.TwoTriangle.reverse
local notation "TPlus" => M3Foundation.TwoTriangle.plusStar
local notation "TMinus" => M3Foundation.TwoTriangle.minusStar

theorem doubleTop_zero_dyad (s t:K) (a b:Vec3 K)
    (h:M3Foundation.TwoTriangle.doubleTop s t (dyad a b)=0):
    a 1*b 0=0∧(a 0+s*a 2)*(b 1-b 0)=0∧a 0*(b 1-b 0+t*b 2)=0∧
      a 0*(b 1-b 0)=s*t*a 2*b 2:=by
  have h00:=congrFun (congrFun h (0:Fin 2)) (0:Fin 2)
  have h01:=congrFun (congrFun h (0:Fin 2)) (1:Fin 2)
  have h10:=congrFun (congrFun h (1:Fin 2)) (0:Fin 2)
  have h11:=congrFun (congrFun h (1:Fin 2)) (1:Fin 2)
  simp [M3Foundation.TwoTriangle.doubleTop,dyad,Matrix.vecMulVec_apply] at h00 h01 h10 h11
  have h00':a 1*b 0=0:=mul_eq_zero.mpr h00
  refine ⟨h00',?_,?_,?_⟩
  · linear_combination h00'-h01
  · linear_combination h00'-h10
  · linear_combination h11+h00'

theorem both_unit_doubleTop_normal (s t:K) (hs:s≠0) (ht:t≠0) (a b:Vec3 K)
    (ha:(![a 0,a 2]:Vec2 K)≠0) (hb:(![b 0-b 1,b 2]:Vec2 K)≠0)
    (h:M3Foundation.TwoTriangle.doubleTop s t (dyad a b)=0):
    a 1*b 0=0∧a 2≠0∧b 2≠0∧a 0= -s*a 2∧b 1-b 0= -t*b 2:=by
  obtain ⟨h0,h1,h2,h3⟩:=doubleTop_zero_dyad s t a b h
  have ha2:a 2≠0:=by
    intro hz
    have ha0:a 0≠0:=by intro he;apply ha;funext j;fin_cases j <;>simp [he,hz]
    rw [hz,mul_zero,zero_mul] at h3
    have hb01: b 1-b 0=0:=(mul_eq_zero.mp h3).resolve_left ha0
    rw [hb01,zero_add] at h2
    have hb2:b 2=0:=(mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ha0)).resolve_left ht
    apply hb
    have hbe:b 0-b 1=0:=by linear_combination -hb01
    funext j;fin_cases j <;>simp [hbe,hb2]
  have hb2:b 2≠0:=by
    intro hz
    have hb01:b 1-b 0≠0:=by
      intro he
      have he':b 0-b 1=0:=by linear_combination -he
      apply hb;funext j;fin_cases j <;>simp [he',hz]
    rw [hz,mul_zero] at h3
    have ha0:a 0=0:=(mul_eq_zero.mp h3).resolve_right hb01
    rw [ha0,zero_add] at h1
    have haa:a 2=0:=(mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hb01)).resolve_left hs
    exact ha2 haa
  have hn:s*t*a 2*b 2≠0:=mul_ne_zero (mul_ne_zero (mul_ne_zero hs ht) ha2) hb2
  have ha0:a 0≠0:=fun he=>hn (by rw [←h3,he,zero_mul])
  have hb01:b 1-b 0≠0:=fun he=>hn (by rw [←h3,he,mul_zero])
  have hA:= (mul_eq_zero.mp h1).resolve_right hb01
  have hB:= (mul_eq_zero.mp h2).resolve_left ha0
  refine ⟨h0,ha2,hb2,?_,?_⟩
  · linear_combination hA
  · linear_combination hB

namespace ExactTriangleChart
namespace VColoopData
variable {D:ExactTriangleChart K} {i:Fin 10} (P:D.VColoopData i)

include P in
theorem both_unit_coloop_normal (hs:D.C.x 1≠0) (ht:D.C.x 5≠0)
    (hstarW:maskEval TPlus (D.R.W i)≠0) (hstarU:maskEval TMinus (D.R.U i)≠0)
    (hV:D.VColoop i):
    let a:Vec3 K:=(D.R.W i).col 2
    let b:Vec3 K:=(D.R.U i).row 2
    a 1*b 0=0∧a 2≠0∧b 2≠0∧a 0= -D.C.x 1*a 2∧ b 1-b 0= -D.C.x 5*b 2:=by
  have htopU:maskEval (TFwd (D.C.x 5)) (D.R.U i)=0:=(D.VColoop_forward_inactive i hV).resolve_right hstarW
  have hzero:=P.doubleTop_zero_of_topzero (Or.inl htopU)
  rw [P.outer] at hzero
  have hW:(![(D.R.W i).col 2 0,(D.R.W i).col 2 2]:Vec2 K)≠0:=by
    convert hstarW using 1
    funext j;fin_cases j <;>simp [Matrix.col,maskEval,M3Foundation.TwoTriangle.plusStar,M3Foundation.TwoTriangle.ev_coord]
  have hU:(![(D.R.U i).row 2 0-(D.R.U i).row 2 1,(D.R.U i).row 2 2]:Vec2 K)≠0:=by
    convert hstarU using 1
    funext j;fin_cases j <;>simp [Matrix.row,maskEval,M3Foundation.TwoTriangle.minusStar,M3Foundation.TwoTriangle.ev_coord,M3Foundation.TwoTriangle.ev_sub]
  exact both_unit_doubleTop_normal _ _ hs ht _ _ hW hU hzero

end VColoopData
end ExactTriangleChart
#print axioms doubleTop_zero_dyad
#print axioms both_unit_doubleTop_normal
#print axioms ExactTriangleChart.VColoopData.both_unit_coloop_normal
end M3TwoTriangle
