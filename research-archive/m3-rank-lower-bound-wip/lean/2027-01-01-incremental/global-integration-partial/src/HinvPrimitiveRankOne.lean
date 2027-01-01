import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Primitive rank-one vector factorization over an arbitrary UFD.
No Bézout hypothesis is imposed (in particular the multivariate
polynomial ring need not be a PID). -/
noncomputable section
namespace M3Integration
open Classical
variable {R I J : Type*} [CommRing R] [IsDomain R]
variable [Fintype I]

def PrimitiveVector (v:I→R) : Prop :=
  ∀ c:R,(∀i,c∣v i)→IsUnit c

theorem primitiveVector_extract [UniqueFactorizationMonoid R] (v:I→R) (hv:v≠0) :
    ∃ (g:R)(u:I→R),g≠0∧u≠0∧PrimitiveVector u∧∀i,v i=g*u i := by
  letI : StrongNormalizationMonoid R:=UniqueFactorizationMonoid.strongNormalizationMonoid
  letI : NormalizedGCDMonoid R:=UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  obtain ⟨i0,hi0⟩:∃i,v i≠0:=by
    by_contra hn
    push Not at hn
    exact hv (funext hn)
  have hI:(Finset.univ:Finset I).Nonempty:=⟨i0,Finset.mem_univ _⟩
  obtain ⟨u,hu,hgcd⟩:=Finset.extract_gcd (s:=(Finset.univ:Finset I)) v hI
  let g:=(Finset.univ:Finset I).gcd v
  have he:∀i,v i=g*u i:=fun i=>hu i (Finset.mem_univ _)
  have hg:g≠0:=by intro hz;apply hi0;rw [he,hz,zero_mul]
  have hu0:u≠0:=by intro hz;apply hi0;rw [he,hz];simp
  refine ⟨g,u,hg,hu0,?_,he⟩
  intro c hc
  apply isUnit_of_dvd_one
  rw [←hgcd]
  exact Finset.dvd_gcd fun i _=>hc i

theorem primitiveVector_proportional [UniqueFactorizationMonoid R]
    (u v:I→R) (hu:u≠0) (hprim:PrimitiveVector u)
    (hcross:∀i j,u i*v j=u j*v i) :
    ∃ c:R,∀i,v i=c*u i := by
  letI : StrongNormalizationMonoid R:=UniqueFactorizationMonoid.strongNormalizationMonoid
  letI : NormalizedGCDMonoid R:=UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  obtain ⟨i0,hi0⟩:∃i,u i≠0:=by
    by_contra hn
    push Not at hn
    exact hu (funext hn)
  let g:=(Finset.univ:Finset I).gcd u
  have hg:IsUnit g:=hprim g (fun i=>Finset.gcd_dvd (Finset.mem_univ i))
  have hdiv:u i0∣(Finset.univ:Finset I).gcd (fun i=>v i0*u i):=by
    apply Finset.dvd_gcd
    intro i _
    rw [mul_comm,hcross]
    exact dvd_mul_right _ _
  have hdiv':u i0∣v i0*g:=hdiv.trans
    (Finset.gcd_mul_left' (Finset.univ:Finset I) u (v i0)).dvd
  have hdiv'':u i0∣v i0:=(hg.dvd_mul_right).mp hdiv'
  obtain ⟨c,hc⟩:=hdiv''
  refine ⟨c,fun i=>mul_left_cancel₀ hi0 ?_⟩
  rw [←hcross i i0,hc]
  ring

theorem primitiveVector_unique [UniqueFactorizationMonoid R]
    (u v:I→R) (hu:u≠0) (hpu:PrimitiveVector u) (hpv:PrimitiveVector v)
    (hcross:∀i j,u i*v j=u j*v i) :
    ∃ c:R,IsUnit c∧∀i,v i=c*u i := by
  obtain ⟨c,hc⟩:=primitiveVector_proportional u v hu hpu hcross
  exact ⟨c,hpv c (fun i=>⟨u i,hc i⟩),hc⟩

theorem primitive_rankOne_columns [UniqueFactorizationMonoid R]
    (A:Matrix I J R) (hA:A≠0)
    (hminor:∀i i' j j',A i j*A i' j'=A i' j*A i j') :
    ∃ (u:I→R)(v:J→R),u≠0∧PrimitiveVector u∧∀i j,A i j=u i*v j := by
  obtain ⟨i0,j0,h0⟩:∃i j,A i j≠0:=by
    by_contra hn
    push Not at hn
    exact hA (Matrix.ext hn)
  have hv:(fun i=>A i j0)≠0:=by
    intro he
    exact h0 (congrFun he i0)
  obtain ⟨g,u,hg,hu,hpu,he⟩:=primitiveVector_extract (fun i=>A i j0) hv
  have hx:(∀j,∃c:R,∀i,A i j=c*u i):=by
    intro j
    apply primitiveVector_proportional u (fun i=>A i j) hu hpu
    intro i i'
    apply mul_left_cancel₀ hg
    have hh:=hminor i i' j0 j
    rw [he i,he i'] at hh
    simpa only [mul_assoc] using hh
  choose v hv using hx
  exact ⟨u,v,hu,hpu,fun i j=>by rw [hv j i,mul_comm]⟩

theorem primitive_rankOne_no_basepoint
    {S:Type*} [CommRing S] (f:R→+*S)
    (A:Matrix I J R) (u:I→R) (v:J→R)
    (hA:∀i j,A i j=u i*v j) (hn:∃i j,f (A i j)≠0) :
    ∃i,f (u i)≠0 := by
  obtain ⟨i,j,hij⟩:=hn
  refine ⟨i,?_⟩
  intro hz
  exact hij (by rw [hA,map_mul,hz,zero_mul])

set_option pp.fullNames true
#print axioms primitiveVector_extract
#print axioms primitiveVector_proportional
#print axioms primitiveVector_unique
#print axioms primitive_rankOne_columns
#print axioms primitive_rankOne_no_basepoint
end M3Integration
