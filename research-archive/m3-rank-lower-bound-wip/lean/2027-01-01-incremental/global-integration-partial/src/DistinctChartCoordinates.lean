import NormalizedBankFinite

/-! Any three independent projected directions imply pairwise distinct
coordinates of the normalized fifth direction, once the fourth is the
all-ones direction and the first three are scaled axes. -/
open scoped Matrix BigOperators
namespace M3Integration
variable {K:Type*} [Field K]

theorem normalized_fifth_injective (x c:Fin 3→K)
    (hc:∀ k,c k≠0)
    (h:∀ k:Fin 3,LinearIndependent K
      (![c k • Pi.single k (1:K),(1:Fin 3→K),x]:Fin 3→Fin 3→K)) :
    Function.Injective x := by
  classical
  intro i j hij
  by_contra hn
  have hnval:i.val≠j.val := fun he=>hn (Fin.ext he)
  let k:Fin 3:=⟨3-i.val-j.val,by omega⟩
  have hki:k≠i := by intro he;have hh:=congrArg Fin.val he;change 3-i.val-j.val=i.val at hh;omega
  have hkj:k≠j := by intro he;have hh:=congrArg Fin.val he;change 3-i.val-j.val=j.val at hh;omega
  let z:Fin 3→K:=![(x i-x k)/c k,-x i,1]
  have hrel:∑ t:Fin 3,z t • (![c k • Pi.single k (1:K),(1:Fin 3→K),x]:Fin 3→Fin 3→K) t=0 := by
    rw [Fin.sum_univ_three]
    funext p
    change ((x i-x k)/c k)*(c k*((Pi.single k (1:K) : Fin 3→K) p))+(-x i)*1+1*x p=0
    by_cases hpk:p=k
    · subst p
      simp only [Pi.single_eq_same,mul_one,one_mul]
      rw [div_mul_cancel₀ _ (hc k)]
      ring
    · have hpij:p=i ∨ p=j := by
        by_contra! hh
        have hpki:p.val≠k.val:=fun he=>hpk (Fin.ext he)
        have hpi:p.val≠i.val:=fun he=>hh.1 (Fin.ext he)
        have hpj:p.val≠j.val:=fun he=>hh.2 (Fin.ext he)
        have hkiv:k.val≠i.val:=fun he=>hki (Fin.ext he)
        have hkjv:k.val≠j.val:=fun he=>hkj (Fin.ext he)
        omega
      have hpx:x p=x i:=hpij.elim (fun he=>congrArg x he) (fun he=>(congrArg x he).trans hij.symm)
      simp [Pi.single_apply,hpk,hpx]
  have hz:=Fintype.linearIndependent_iff.mp (h k) z hrel 2
  exact one_ne_zero hz

#print axioms normalized_fifth_injective
end M3Integration
