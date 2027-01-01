import CNoConicFinalPack
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! A polynomial matrix has the same column-space dimension as
its symbolic fraction-field evaluation on a nonempty polynomial
open set. This uses a finite rational column basis and denominators,
not an unverified assertion about generic specialization. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3NoConic MvPolynomial Module
variable {K σ I J:Type*} [Field K] [Finite σ] [Fintype I] [Fintype J]

abbrev PolyFraction (σ K:Type*) [Field K] := FractionRing (MvPolynomial σ K)

def symbolicColumns (M:I→J→MvPolynomial σ K) (j:J) : I→PolyFraction σ K :=
  fun i=>algebraMap (MvPolynomial σ K) (PolyFraction σ K) (M i j)

def specializedColumns (M:I→J→MvPolynomial σ K) (eta:σ→K) (j:J) : I→K :=
  fun i=>MvPolynomial.eval eta (M i j)

theorem polynomial_column_span_open (M:I→J→MvPolynomial σ K) :
    ∃ p:MvPolynomial σ K,p≠0 ∧ ∀ eta:σ→K,MvPolynomial.eval eta p≠0→
      Module.finrank K (Submodule.span K (Set.range (specializedColumns M eta)))=
      Module.finrank (PolyFraction σ K) (Submodule.span (PolyFraction σ K) (Set.range (symbolicColumns M))) := by
  let R:=MvPolynomial σ K
  let F:=PolyFraction σ K
  let v:=symbolicColumns M
  let r:=Module.finrank F (Submodule.span F (Set.range v))
  obtain ⟨f,hf,hspan,hli⟩:=Submodule.exists_fun_fin_finrank_span_eq F (Set.range v)
  choose a ha using hf
  have hva(k:Fin r):v (a k)=f k:=ha k
  have hspan':Submodule.span F (Set.range (v∘a))=Submodule.span F (Set.range v) := by
    rw [show v∘a=f from funext hva]
    exact hspan
  have hli':LinearIndependent F (v∘a) :=by rwa [show v∘a=f from funext hva]
  have hrepr(j:J):∃ c:Fin r→F,∑ k,c k • (v (a k))=v j := by
    apply (Submodule.mem_span_range_iff_exists_fun _).mp
    change v j∈Submodule.span F (Set.range (v∘a))
    rw [hspan']
    exact Submodule.subset_span ⟨j,rfl⟩
  choose c hc using hrepr
  obtain ⟨d,q,hd,hq⟩:=clear_fraction_family (R:=R) (F:=F) (fun u:J×Fin r=>c u.1 u.2)
  have hpoly(i:I)(j:J):d*M i j=∑ k:Fin r,q (j,k)*M i (a k) := by
    apply IsFractionRing.injective R F
    simp only [map_mul,map_sum,hq]
    have he:=congrFun (hc j) i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
    change (∑ k,c j k*algebraMap R F (M i (a k)))=algebraMap R F (M i j) at he
    rw [←he,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  let N:I→Fin r→R:=fun i k=>M i (a k)
  have hn:¬∃ b,relationVector N b := by
    rintro ⟨b,hb,hrel⟩
    let x:Fin r→F:=fun k=>algebraMap R F (b k)
    have hzero:(∑ k,x k • (v∘a) k)=0:=by
      funext i
      have hh:=congrArg (algebraMap R F) (hrel i)
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Pi.zero_apply]
      change (∑ k,x k*v (a k) i)=0
      simpa [N,x,v,symbolicColumns,map_sum,map_mul,mul_comm] using hh
    have hz:=Fintype.linearIndependent_iff.mp hli' x hzero
    apply hb
    funext k
    exact IsFractionRing.injective R F (by simpa [x] using hz k)
  obtain ⟨p,hp,hp'⟩:=absent_poly_relation_open N hn
  refine ⟨d*p,mul_ne_zero hd hp,?_⟩
  intro eta hη
  rw [map_mul] at hη
  let w:=specializedColumns M eta
  have hLI:LinearIndependent K (w∘a):=by
    apply Fintype.linearIndependent_iff.mpr
    intro y hy
    have hye(i:I):∑ k,MvPolynomial.eval eta (N i k)*y k=0:=by
      have he:=congrFun hy i
      simpa [N,w,specializedColumns,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using he
    exact congrFun (hp' eta (mul_ne_zero_iff.mp hη).2 y hye)
  have hwspan:Submodule.span K (Set.range (w∘a))=Submodule.span K (Set.range w) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro y ⟨k,rfl⟩
      exact Submodule.subset_span ⟨a k,rfl⟩
    · apply Submodule.span_le.mpr
      rintro y ⟨j,rfl⟩
      apply (Submodule.mem_span_range_iff_exists_fun _).mpr
      refine ⟨fun k=>MvPolynomial.eval eta (q (j,k))/MvPolynomial.eval eta d,?_⟩
      funext i
      have he:=congrArg (MvPolynomial.eval eta) (hpoly i j)
      simp only [map_mul,map_sum] at he
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,w,specializedColumns]
      apply (mul_left_cancel₀ (mul_ne_zero_iff.mp hη).1)
      rw [Finset.mul_sum,he]
      apply Finset.sum_congr rfl
      intro k _
      field_simp [(mul_ne_zero_iff.mp hη).1]
  change Module.finrank K (Submodule.span K (Set.range w))=r
  rw [←hwspan,finrank_span_eq_card hLI,Fintype.card_fin]

set_option pp.fullNames true
#print axioms polynomial_column_span_open
end M3Integration
