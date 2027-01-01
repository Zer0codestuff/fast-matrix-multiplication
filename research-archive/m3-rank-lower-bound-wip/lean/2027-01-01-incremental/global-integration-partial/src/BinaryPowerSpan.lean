import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Basic

/-! Elementary surjectivity of the binary powers span. This is
stronger and simpler than counting adjacent syzygies: use a
Bézout inverse of M^m modulo L, take a degree<10 remainder,
subtract and divide by L, and induct. No separability or
algebraic geometry is used. -/
noncomputable section
open Classical
open scoped BigOperators
namespace M3Integration
open Polynomial
variable {F:Type*} [Field F]

def binaryPowerSpan (L M:F[X]) (m d:Nat) : Submodule F F[X]:=
  Submodule.span F {p | ∃ i:Nat,i≤m∧∃ q:F[X],q.natDegree≤d∧p=L^i*M^(m-i)*q}

def polyMulLin (L:F[X]) : F[X]→ₗ[F]F[X] where
  toFun p:=L*p
  map_add' p q:=mul_add _ _ _
  map_smul' c p:=by rw [Algebra.smul_def,mul_left_comm,←Algebra.smul_def];rfl

theorem binaryPowerSpan_mul_left (L M:F[X]) (m d:Nat):
    (binaryPowerSpan L M m d).map (polyMulLin L)≤binaryPowerSpan L M (m+1) d := by
  rw [binaryPowerSpan,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro p ⟨q,⟨i,hi,z,hz,rfl⟩,rfl⟩
  apply Submodule.subset_span
  refine ⟨i+1,by omega,z,hz,?_⟩
  change L*(L^i*M^(m-i)*z)=L^(i+1)*M^((m+1)-(i+1))*z
  rw [show (m+1)-(i+1)=m-i by omega,pow_succ]
  ring

theorem binaryPowerSpan_all (L M:F[X]) (d:Nat)
    (hd:0<d) (hL:L.natDegree=d) (hM:M.natDegree=d)
    (hLM:IsCoprime L M):
    ∀ m:Nat,∀ p:F[X],p.natDegree≤d*(m+1)→p∈binaryPowerSpan L M m d := by
  intro m
  induction m with
  | zero =>
    intro p hp
    apply Submodule.subset_span
    exact ⟨0,by omega,p,by simpa using hp,by simp⟩
  | succ m IH =>
    intro p hp
    obtain ⟨a,b,hab⟩:IsCoprime L (M^(m+1)):=hLM.pow_right
    let r: F[X]:=(b*p)%L
    let q:F[X]:=a*p+M^(m+1)*((b*p)/L)
    have hL0:L≠0:=by intro hz;rw [hz,natDegree_zero] at hL;omega
    have hr:r.natDegree<d:=by
      change ((b*p)%L).natDegree<d
      rw [←hL]
      exact Polynomial.natDegree_mod_lt _ (by omega)
    have hdiv:b*p=r+L*((b*p)/L):=by
      change b*p=(b*p)%L+L*((b*p)/L)
      exact (EuclideanDomain.mod_add_div (b*p) L).symm
    have he:p=L*q+M^(m+1)*r:=by
      change p=L*(a*p+M^(m+1)*((b*p)/L))+M^(m+1)*r
      calc
        p=(a*L+b*M^(m+1))*p:=by rw [hab,one_mul]
        _=L*(a*p)+M^(m+1)*(b*p):=by ring
        _=L*(a*p)+M^(m+1)*(r+L*((b*p)/L)):=congrArg (fun z=>L*(a*p)+M^(m+1)*z) hdiv
        _=_:=by ring
    have hq:q.natDegree≤d*(m+1):=by
      by_cases hz:q=0
      · simp [hz]
      · have hqeq:L*q=p-M^(m+1)*r:=by rw [he];ring
        have hn:(L*q).natDegree≤d*(m+2):=by
          rw [hqeq]
          have hm:(M^(m+1)).natDegree≤d*(m+1):=by
            rw [natDegree_pow,hM,Nat.mul_comm]
          have hmr := natDegree_mul_le_of_le hm (le_of_lt hr)
          have hmr2:(M^(m+1)*r).natDegree≤d*(m+2):=hmr.trans (by nlinarith)
          exact (natDegree_sub_le_of_le (show p.natDegree≤d*(m+2) from hp) hmr2).trans (max_self _).le
        rw [natDegree_mul hL0 hz,hL] at hn
        nlinarith
    have hqmem:=IH q hq
    have hLq:L*q∈binaryPowerSpan L M (m+1) d:=
      binaryPowerSpan_mul_left L M m d ⟨q,hqmem,rfl⟩
    have hrmem:M^(m+1)*r∈binaryPowerSpan L M (m+1) d:=by
      apply Submodule.subset_span
      exact ⟨0,by omega,r,le_of_lt hr,by simp⟩
    rw [he]
    exact Submodule.add_mem _ hLq hrmem

set_option pp.fullNames true
#print axioms binaryPowerSpan_mul_left
#print axioms binaryPowerSpan_all
end M3Integration
