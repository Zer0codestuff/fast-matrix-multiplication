import HinvHomogeneousCurveSubstitution
import Mathlib.Algebra.MvPolynomial.Funext

/-! A primitive bi-homogeneous kernel vector on the smooth split
quadric cannot have both injective ruling variation and restriction
degree two along a degree-six projective binary curve. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
variable {K:Type*} [Field K] [IsAlgClosed K]

def segreWeightA:Fin 4→Nat := ![1,1,0,0]
def segreWeightB:Fin 4→Nat := ![0,0,1,1]

def segreJoin {F:Type*} (a b:Fin 2→F):Fin 4→F:=![a 0,a 1,b 0,b 1]

theorem segreJoin_nonzero_left {F:Type*} [Zero F] (a b:Fin 2→F)
    (ha:a≠0):segreJoin a b≠0:=by
  intro hz
  apply ha
  funext i
  fin_cases i
  · exact congrFun hz 0
  · exact congrFun hz 1

theorem smooth_kernel_degree_impossible
    (u:Fin 3→MvPolynomial (Fin 4) K) (c d:Nat)
    (hU:∀i,(u i).IsWeightedHomogeneous segreWeightA c)
    (hU':∀i,(u i).IsWeightedHomogeneous segreWeightB d)
    (hbase:∀a b:Fin 2→K,a≠0→b≠0→∃i,eval (segreJoin a b) (u i)≠0)
    (hvarA:∃ a a' b:Fin 2→K,∃i,eval (segreJoin a b) (u i)≠eval (segreJoin a' b) (u i))
    (hvarB:∃ a b b':Fin 2→K,∃i,eval (segreJoin a b) (u i)≠eval (segreJoin a b') (u i))
    (a b:Fin 2→MvPolynomial (Fin 2) K) (m n:Nat)
    (hsum:m+n=6)
    (haHom:∀i,(a i).IsHomogeneous m) (hbHom:∀i,(b i).IsHomogeneous n)
    (habase:BinaryBasepointFree a) (hbbase:BinaryBasepointFree b)
    (hcross:∀ x:Fin 2→K,x≠0→∀i j,
      eval (segreJoin (fun q=>eval x (a q)) (fun q=>eval x (b q))) (u i)*
        eval x (binaryVeronese j)=
      eval (segreJoin (fun q=>eval x (a q)) (fun q=>eval x (b q))) (u j)*
        eval x (binaryVeronese i)) : False := by
  have hc:0<c:=by
    by_contra! h
    have hc0:c=0:=by omega
    obtain ⟨a,a',b,i,hi⟩:=hvarA
    apply hi
    apply zero_weight_eval_independent (u i) segreWeightA (hc0 ▸ hU i)
    intro q hq
    fin_cases q <;> simp [segreWeightA,segreJoin] at hq ⊢
  have hd:0<d:=by
    by_contra! h
    have hd0:d=0:=by omega
    obtain ⟨a,b,b',i,hi⟩:=hvarB
    apply hi
    apply zero_weight_eval_independent (u i) segreWeightB (hd0 ▸ hU' i)
    intro q hq
    fin_cases q <;> simp [segreWeightB,segreJoin] at hq ⊢
  let k:=segreJoin a b
  let w:Fin 4→Nat:=fun i=>m*segreWeightA i+n*segreWeightB i
  have hk(i:Fin 4):(k i).IsHomogeneous (w i):=by
    fin_cases i <;> simp [k,w,segreJoin,segreWeightA,segreWeightB,haHom,hbHom]
  let v:Fin 3→MvPolynomial (Fin 2) K:=fun i=>aeval k (u i)
  have hvHom(i:Fin 3):(v i).IsHomogeneous (m*c+n*d):=
    homogeneous_substitution_weighted w (u i) k (m*c+n*d)
      (two_weight_homogeneous_combination (u i) segreWeightA segreWeightB c d m n (hU i) (hU' i)) hk
  have hvEval(x:Fin 2→K)(i:Fin 3):
      eval x (v i)=eval (segreJoin (fun q=>eval x (a q)) (fun q=>eval x (b q))) (u i):=by
    change eval x (aeval k (u i))=_
    rw [eval_comp_substitution]
    rw [show (fun i=>eval x (k i))=segreJoin (fun q=>eval x (a q)) (fun q=>eval x (b q)) from by
      funext j;fin_cases j <;> rfl]
  have hvbase:BinaryBasepointFree v:=by
    intro x hx
    have ha0:(fun q=>eval x (a q))≠0:=by
      obtain ⟨i,hi⟩:=habase x hx
      intro hz
      exact hi (congrFun hz i)
    have hb0:(fun q=>eval x (b q))≠0:=by
      obtain ⟨i,hi⟩:=hbbase x hx
      intro hz
      exact hi (congrFun hz i)
    obtain ⟨i,hi⟩:=hbase _ _ ha0 hb0
    exact ⟨i,by rw [hvEval];exact hi⟩
  have hpoly(i j:Fin 3):v i*binaryVeronese j=v j*binaryVeronese i:=by
    apply MvPolynomial.funext
    intro x
    simp only [map_mul]
    by_cases hx:x=0
    · have hzero(j:Fin 3):eval x (binaryVeronese j)=0:=by rw [hx];fin_cases j <;> simp [binaryVeronese]
      rw [hzero,hzero,mul_zero,mul_zero]
    · rw [hvEval,hvEval]
      exact hcross x hx i j
  have hdeg:=binaryVeronese_degree_rigid v (m*c+n*d) hvbase hvHom hpoly
  have hm:m≤m*c:=by nlinarith
  have hn:n≤n*d:=by nlinarith
  omega

set_option pp.fullNames true
#print axioms segreJoin_nonzero_left
#print axioms smooth_kernel_degree_impossible
end M3Integration
