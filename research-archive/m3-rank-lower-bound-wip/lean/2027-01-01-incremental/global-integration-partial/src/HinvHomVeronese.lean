import HinvHomRootFactor
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Homogeneous geometric recurrence, preserving the infinity node. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
open scoped BigOperators
variable {F:Type*} [Field F]

def veroneseHom (s t:F) (n:Nat) :Fin (n+1)→F:=fun j=>s^(n-j.val)*t^j.val

theorem veroneseHom_nonzero {n:Nat} (s t:F) (hn:s≠0∨t≠0):
    veroneseHom s t n≠0 := by
  intro hz
  rcases hn with hs|ht
  · have hh:=congrFun hz 0
    change s^(n-(0:Fin (n+1)).val)*t^(0:Fin (n+1)).val=0 at hh
    simp [hs] at hh
  · have hh:=congrFun hz (Fin.last n)
    simp [veroneseHom,ht] at hh

theorem veroneseHom_recurrence (s t:F) (n:Nat) (k:Fin n):
    s*veroneseHom s t n ⟨k.val+1,by omega⟩=
      t*veroneseHom s t n (Fin.castLE (by omega:n≤n+1) k) := by
  change s*(s^(n-(k.val+1))*t^(k.val+1))=t*(s^(n-k.val)*t^k.val)
  rw [pow_succ,←show n-(k.val+1)+1=n-k.val by omega,pow_succ]
  ring

theorem homogeneous_geometric_line (s t:F) (hn:s≠0∨t≠0) (v:Fin 6→F)
    (h:∀k:Fin 5,s*v ⟨k.val+1,by omega⟩=t*v (Fin.castLE (by decide:5≤6) k)):
    v∈F∙veroneseHom s t 5 := by
  by_cases hs:s=0
  · have ht:t≠0:=hn.resolve_left (fun hn=>hn hs)
    have hz(k:Fin 5):v (Fin.castLE (by decide:5≤6) k)=0:=by
      have hh:=h k
      rw [hs,zero_mul] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left ht
    refine Submodule.mem_span_singleton.mpr ⟨v 5/t^5,?_⟩
    funext j
    by_cases hj:j.val<5
    · let i:Fin 5:=⟨j.val,hj⟩
      have he:Fin.castLE (by decide:5≤6) i=j:=rfl
      have hh:=hz i
      rw [he] at hh
      change (v 5/t^5)*(s^(5-j.val)*t^j.val)=v j
      rw [hs,zero_pow (by omega:5-j.val≠0),zero_mul,mul_zero,hh]
    · have hJ:j=5:=Fin.ext (by omega)
      subst j
      change (v 5/t^5)*(s^(5-5)*t^5)=v 5
      simp [ht,div_mul_cancel₀]
  · have hrec(k:Fin 5):v ⟨k.val+1,by omega⟩=(t/s)*v (Fin.castLE (by decide:5≤6) k):=by
      apply mul_left_cancel₀ hs
      rw [h]
      field_simp
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp (geometric_recurrence_line (t/s) v hrec)
    refine Submodule.mem_span_singleton.mpr ⟨a/s^5,?_⟩
    funext j
    have hh:=congrFun ha j
    change a*(t/s)^j.val=v j at hh
    rw [←hh]
    change (a/s^5)*(s^(5-j.val)*t^j.val)=_
    rw [div_pow]
    have hs5:s^5≠0:=pow_ne_zero _ hs
    have hsJ:s^j.val≠0:=pow_ne_zero _ hs
    have hpow:s^5=s^(5-j.val)*s^j.val:=by rw [←pow_add,show 5-j.val+j.val=5 by omega]
    rw [hpow]
    field_simp [hs] <;> ring

set_option pp.fullNames true
#print axioms veroneseHom_nonzero
#print axioms veroneseHom_recurrence
#print axioms homogeneous_geometric_line
end M3Integration
