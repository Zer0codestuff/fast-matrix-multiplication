import PolynomialRankOpen
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A rational nullspace may be represented by finitely many
polynomial vectors after denominators are cleared. Together with
the generic rank equality this gives an actual kernel basis at
each point of one nonempty polynomial open. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3NoConic MvPolynomial Module
variable {K σ I J:Type*} [Field K] [Finite σ] [Fintype I] [Fintype J]

def symbolicMatrix (M:I→J→MvPolynomial σ K) : Matrix I J (PolyFraction σ K) :=
  Matrix.of fun i j=>symbolicColumns M j i

def specializedMatrix (M:I→J→MvPolynomial σ K) (eta:σ→K) : Matrix I J K :=
  Matrix.of fun i j=>specializedColumns M eta j i

theorem polynomial_kernel_open (M:I→J→MvPolynomial σ K) :
    let F:=PolyFraction σ K
    let r:=Module.finrank F (symbolicMatrix M).mulVecLin.ker
    ∃ (q:Fin r→J→MvPolynomial σ K) (p:MvPolynomial σ K),p≠0 ∧
      (∀ k i,∑ j,M i j*q k j=0) ∧
      ∀ eta:σ→K,MvPolynomial.eval eta p≠0→
        LinearIndependent K (fun k:Fin r=>fun j=>MvPolynomial.eval eta (q k j)) ∧
        Submodule.span K (Set.range fun k:Fin r=>fun j=>MvPolynomial.eval eta (q k j))=
          (specializedMatrix M eta).mulVecLin.ker := by
  classical
  let R:=MvPolynomial σ K
  let F:=PolyFraction σ K
  let H:Submodule F (J→F):=(symbolicMatrix M).mulVecLin.ker
  let r:=Module.finrank F H
  let B:=Module.finBasis F H
  let v:Fin r→J→F:=fun k=>(B k).val
  have hLI:LinearIndependent F v:=B.linearIndependent.map' H.subtype
    (LinearMap.ker_eq_bot.mpr H.subtype_injective)
  obtain ⟨d,a,hd,ha⟩:=clear_fraction_family (R:=R) (F:=F) (fun u:Fin r×J=>v u.1 u.2)
  let q:Fin r→J→R:=fun k j=>a (k,j)
  have hd0:algebraMap R F d≠0:=fun he=>hd (IsFractionRing.injective R F (by simpa using he))
  have hnull(k:Fin r)(i:I):∑ j,M i j*q k j=0 := by
    apply IsFractionRing.injective R F
    simp only [map_sum,map_mul,q,ha,map_zero]
    have he:=congrFun (LinearMap.mem_ker.mp (B k).property) i
    change (∑ j,algebraMap R F (M i j)*v k j)=0 at he
    rw [←mul_zero (algebraMap R F d),←he,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  let N:J→Fin r→R:=fun j k=>q k j
  have hn:¬∃ b,relationVector N b := by
    rintro ⟨b,hb,hrel⟩
    let x:Fin r→F:=fun k=>algebraMap R F (b k)
    have hzero:(∑ k,x k • v k)=0:=by
      funext j
      have hh:=congrArg (algebraMap R F) (hrel j)
      simp only [map_sum,map_mul,map_zero,N,q,ha] at hh
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,x,Pi.zero_apply]
      apply (mul_left_cancel₀ hd0)
      rw [mul_zero,Finset.mul_sum,←hh]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hz:=Fintype.linearIndependent_iff.mp hLI x hzero
    apply hb
    funext k
    exact IsFractionRing.injective R F (by simpa [x] using hz k)
  obtain ⟨p,hp,hp'⟩:=absent_poly_relation_open N hn
  obtain ⟨s,hs,hs'⟩:=polynomial_column_span_open M
  refine ⟨q,p*s,mul_ne_zero hp hs,hnull,?_⟩
  intro eta hη
  rw [map_mul] at hη
  let y:Fin r→J→K:=fun k j=>MvPolynomial.eval eta (q k j)
  have hy:LinearIndependent K y:=by
    apply Fintype.linearIndependent_iff.mpr
    intro b hb
    have hzero(j:J):∑ k,MvPolynomial.eval eta (N j k)*b k=0:=by
      have he:=congrFun hb j
      simpa [N,y,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using he
    exact congrFun (hp' eta (mul_ne_zero_iff.mp hη).1 b hzero)
  refine ⟨hy,?_⟩
  have hle:Submodule.span K (Set.range y)≤(specializedMatrix M eta).mulVecLin.ker:=by
    apply Submodule.span_le.mpr
    rintro z ⟨k,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    have he:=congrArg (MvPolynomial.eval eta) (hnull k i)
    change (∑ j, MvPolynomial.eval eta (M i j)*MvPolynomial.eval eta (q k j))=0
    simpa only [map_sum,map_mul,map_zero] using he
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [finrank_span_eq_card hy,Fintype.card_fin]
  have hR:=hs' eta (mul_ne_zero_iff.mp hη).2
  have hRank:(specializedMatrix M eta).rank=(symbolicMatrix M).rank:=hR
  have hA:=(specializedMatrix M eta).mulVecLin.finrank_range_add_finrank_ker
  have hB:=(symbolicMatrix M).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card] at hA hB
  change Module.finrank K (specializedMatrix M eta).mulVecLin.ker≤r
  change (symbolicMatrix M).rank+r=Fintype.card J at hB
  omega

set_option pp.fullNames true
#print axioms polynomial_kernel_open
end M3Integration
