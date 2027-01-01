import ConicSplitRowRank
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree


/-! A one-dimensional split relation cannot have between two and
five distinct active node groups. Lagrange separation is completely
elementary over every field. -/
open scoped Matrix BigOperators
namespace M3Integration
open Module Polynomial
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
variable {n:Nat}

open Classical in
theorem split_relation_groups_one_or_six
    (g:I→Fin n) (w k:I→K) (t:Fin n→K) (ht:Function.Injective t)
    (b:I→Fin 3→K)
    (R:Matrix I (Fin 5×Fin 3) K)
    (hR:∀ i x,R i x=w i*t (g i)^x.1.val*b i x.2)
    (hk:k∈R.transpose.mulVecLin.ker) (hk0:k≠0)
    (hker:Module.finrank K R.transpose.mulVecLin.ker=1) :
    let P:Finset (Fin n):=(Finset.univ.filter (fun i=>k i≠0)).image g
    P.card=1 ∨ 6≤P.card := by
  classical
  let P:Finset (Fin n):=(Finset.univ.filter (fun i=>k i≠0)).image g
  change P.card=1 ∨ 6≤P.card
  by_cases hP:6≤P.card
  · exact Or.inr hP
  left
  obtain ⟨i0,hi0⟩:∃ i,k i≠0:=by by_contra! h;exact hk0 (funext h)
  let j0:=g i0
  have hj0:j0∈P:=Finset.mem_image.mpr ⟨i0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi0⟩,rfl⟩
  let f:K[X]:=∏ j∈P.erase j0,(X-C (t j))
  have hfdeg:f.natDegree<5 := by
    have hh:natDegree f≤(P.erase j0).card := by
      unfold f
      calc
        _≤∑ j∈P.erase j0,(X-C (t j)).natDegree := natDegree_prod_le _ _
        _=_:=by simp
    have hc:=Finset.card_erase_add_one hj0
    omega
  have hf0:f.eval (t j0)≠0 := by
    simp only [f,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr (fun j hj=>sub_ne_zero.mpr (fun he=>(Finset.mem_erase.mp hj).1 (ht he.symm)))
  have hfz(j:Fin n)(hj:j∈P)(hne:j≠j0):f.eval (t j)=0:=by
    simp only [f,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne,hj⟩) (sub_self _)
  let k':I→K:=fun i=>f.eval (t (g i))*k i
  have hk':k'∈R.transpose.mulVecLin.ker := by
    apply LinearMap.mem_ker.mpr
    funext x
    change ∑ i,R i x*k' i=0
    -- Every shifted exponent here must be at most four. The relation
    -- restricted by interpolation is proved below by separating node
    -- moments, not by multiplying the k-th word by the polynomial.
    have hmoment(e:Fin 5):∑ i,w i*(t (g i))^e.val*b i x.2*k i=0 := by
      have hh:=congrFun (LinearMap.mem_ker.mp hk) (e,x.2)
      change ∑ i,R i (e,x.2)*k i=0 at hh
      simpa only [hR] using hh
    have hlin:∑ i,w i*b i x.2*k i*f.eval (t (g i))=0 := by
      have he(z:K):f.eval z=∑ e:Fin 5,f.coeff e.val*z^e.val := by
        rw [Polynomial.eval_eq_sum_range' hfdeg z,←Fin.sum_univ_eq_sum_range]
      simp_rw [he,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro e _
      have hh:(∑ i,w i*b i x.2*k i*(f.coeff e.val*t (g i)^e.val))=
          f.coeff e.val*(∑ i,w i*t (g i)^e.val*b i x.2*k i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hh,hmoment,mul_zero]
    have hloc(i:I):t (g i)^x.1.val*(f.eval (t (g i))*k i)=
        t j0^x.1.val*(f.eval (t (g i))*k i) := by
      by_cases hh:k i=0
      · simp [hh]
      by_cases he:g i=j0
      · rw [he]
      · have hj:g i∈P:=Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,rfl⟩
        rw [hfz _ hj he,zero_mul,mul_zero,mul_zero]
    have he:(∑ i,R i x*k' i)=t j0^x.1.val*(∑ i,w i*b i x.2*k i*f.eval (t (g i))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hR]
      change (w i*t (g i)^x.1.val*b i x.2)*(f.eval (t (g i))*k i)=_
      calc
        _=w i*b i x.2*(t (g i)^x.1.val*(f.eval (t (g i))*k i)) := by ring
        _=_ := by rw [hloc];ring
    rw [he,hlin,mul_zero]
  have hkspan:K∙k=R.transpose.mulVecLin.ker := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hk)
    rw [finrank_span_singleton hk0,hker]
  rw [←hkspan] at hk'
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hk'
  have hc0:c≠0 := by
    intro hz
    have hh:=congrFun hc i0
    simp [hz,k',j0,hf0,hi0] at hh
  have hsingle:P⊆{j0}:=by
    intro j hj
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
    have hi0':k i≠0:=(Finset.mem_filter.mp hi).2
    by_contra hn
    have hne:g i≠j0:=by simpa using hn
    have hh:=congrFun hc i
    change c*k i=f.eval (t (g i))*k i at hh
    rw [hfz _ hj hne,zero_mul] at hh
    exact mul_ne_zero hc0 hi0' hh
  have he:=Finset.card_le_card hsingle
  simp at he
  have hp0:=Finset.card_pos.mpr ⟨j0,hj0⟩
  omega

set_option pp.fullNames true
#print axioms split_relation_groups_one_or_six
end M3Integration
