import BMixedCClassPack
import BZeroAlgebraPack


/- SOURCE R09MixedCLine.lean -/
namespace M3Graph.R09Loc
open scoped Matrix
variable {K:Type*} [Field K]
def lineLp (p:K) (x:Test6 K):Prop:=x 2=0∧x 3=-(p-1)*x 0∧x 4=-(p-1)*x 1∧x 5=0

def mixedCClass (p:K) (x:Test6 K):Prop:=MixedCRankClass p (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

private theorem mixedC_Z (p:K) (x:Test6 K) (h:mixedCClass p x) (h5:x 5≠0):rayZ x:=by
  rcases h with h|h|h
  · exact False.elim (h5 h.2.2.2)
  · exact False.elim (h5 h.2.2.2)
  · exact h
private theorem mixedC_nonZ (p:K) (x:Test6 K) (h:mixedCClass p x) (h5:x 5=0):lineR x∨lineLp p x:=by
  rcases h with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl ⟨h.2.1,h.2.2.1,h.2.2.2.2.symm.trans h5,h5⟩
private theorem mixedC_Z_prop (x y:Test6 K) (hx:rayZ x) (hy:rayZ y) (hx5:x 5≠0):∃lam:K,y=lam•x:=by
  have hx4:x 4≠0:=by intro he;exact hx5 (hx.2.2.2.2.trans he)
  refine ⟨y 4/x 4,?_⟩
  funext i;fin_cases i <;>simp [Pi.smul_apply,smul_eq_mul,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2,hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.1,hy.2.2.2.2,hx4]

/-- Only R and L' can contain three distinct collinear C rank-two rays. -/
theorem mixedC_three_collinear (p:K) (x y:Test6 K) (hx:mixedCClass p x) (hy:mixedCClass p y) (hz:mixedCClass p (x+y))
    (hx0:x≠0) (hy0:y≠0) (hind:∀lam:K,y≠lam•x):
    (lineR x∧lineR y)∨(lineLp p x∧lineLp p y):=by
  have hx5:x 5=0:=by
    by_contra hn
    have hX:=mixedC_Z p x hx hn
    by_cases hy5:y 5=0
    · have hZ:=mixedC_Z p (x+y) hz (by simpa [Pi.add_apply,hy5] using hn)
      obtain ⟨lam,he⟩:=mixedC_Z_prop x (x+y) hX hZ hn
      apply hind (lam-1)
      funext i
      have hh:=congrFun he i
      change x i+y i=lam*x i at hh
      change y i=(lam-1)*x i
      linear_combination hh
    · obtain ⟨lam,he⟩:=mixedC_Z_prop x y hX (mixedC_Z p y hy hy5) hn
      exact hind lam he
  have hy5:y 5=0:=by
    by_contra hn
    have hZ:=mixedC_Z p (x+y) hz (by simpa [Pi.add_apply,hx5] using hn)
    obtain ⟨lam,he⟩:=mixedC_Z_prop y (x+y) (mixedC_Z p y hy hn) hZ hn
    have hlam:lam=1:=by
      apply mul_left_cancel₀ hn
      simpa [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx5,mul_comm] using (congrFun he (5:Fin 6)).symm
    subst lam
    exact hx0 (by simpa using he)
  have HX:=mixedC_nonZ p x hx hx5
  have HY:=mixedC_nonZ p y hy hy5
  have HZ:=mixedC_nonZ p (x+y) hz (by simp [Pi.add_apply,hx5,hy5])
  rcases HX with hX|hX <;>rcases HY with hY|hY
  · exact Or.inl ⟨hX,hY⟩
  · rcases HZ with hZ|hZ
    · have hy1:y 1=0:=by simpa [Pi.add_apply,hX.1] using hZ.1
      exact Or.inl ⟨hX,⟨hy1,hY.1,by simp [hY.2.2.1,hy1],hy5⟩⟩
    · have hx3:x 3=-(p-1)*x 0:=by
        have hh:=hZ.2.1
        simp only [Pi.add_apply] at hh
        linear_combination hh-hY.2.1
      exact Or.inr ⟨⟨hX.2.1,hx3,by simp [hX.1,hX.2.2.1],hx5⟩,hY⟩
  · rcases HZ with hZ|hZ
    · have hx1:x 1=0:=by simpa [Pi.add_apply,hY.1] using hZ.1
      exact Or.inl ⟨⟨hx1,hX.1,by simp [hX.2.2.1,hx1],hx5⟩,hY⟩
    · have hy3:y 3=-(p-1)*y 0:=by
        have hh:=hZ.2.1
        simp only [Pi.add_apply] at hh
        linear_combination hh-hX.2.1
      exact Or.inr ⟨hX,⟨hY.2.1,hy3,by simp [hY.1,hY.2.2.1],hy5⟩⟩
  · exact Or.inr ⟨hX,hY⟩
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.mixedC_three_collinear
