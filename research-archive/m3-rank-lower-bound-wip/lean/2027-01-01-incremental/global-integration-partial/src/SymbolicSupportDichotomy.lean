import MatrixMapInjective
import SymbolicNativeTape
import DenseNormalizedSource
import PolynomialAllSubsetRanks

/-! The exact generic support condition extends even to an
algebraic closure of the rational source field. For every fixed
support, either the held literal beta bank or the complementary
evaluated mask bank is injective. This finite dichotomy avoids
any rational specialization of an algebraic extension. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Atoms MvPolynomial Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def betaRows (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (J:Finset I) :
    Matrix ↥J (Fin 3×Fin 3) K:=fun i a=>T.V i.val a.2 a.1

theorem betaRows_mulVec (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (J:Finset I)
    (x:Fin 3×Fin 3→K) (i:↥J) :
    (betaRows T J).mulVec x i=T.beta (Matrix.of fun s q=>x (s,q)) i.val := by
  simp [betaRows,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,MatrixTape.beta,MatrixTape.gamma,MatrixTape.rotate,mul_comm]

def maskRowsPoly (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (J:Finset I) :
    ↥J→Fin 3→MvPolynomial (Fin 3) K:=fun i p=>physicalMaskPolynomial T i.val p

theorem specialized_maskRows_mulVec (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (J:Finset I)
    (eta u:Fin 3→K) (i:↥J) :
    (specializedMatrix (maskRowsPoly T J) eta).mulVec u i=T.maskLin eta u i.val := by
  rw [T.maskLin_dot,dotProduct_comm]
  simp [specializedMatrix,specializedColumns,maskRowsPoly,physicalMaskPolynomial_eval,Matrix.mulVec,dotProduct]

theorem symbolic_support_dichotomy
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (hAtoms:(cAtoms T).card≤1) (J:Finset I) :
    Function.Injective (betaRows T J).mulVecLin ∨
    Function.Injective (symbolicMatrix (maskRowsPoly T (Finset.univ\J))).mulVecLin := by
  by_cases hB:Function.Injective (betaRows T J).mulVecLin
  · exact Or.inl hB
  · right
    have hker:(betaRows T J).mulVecLin.ker≠⊥:=fun h=>hB (LinearMap.ker_eq_bot.mp h)
    obtain ⟨x,hx,hx0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hker
    let B:MatThree K:=Matrix.of fun s q=>x (s,q)
    have hB0:B≠0:=by
      intro hz
      apply hx0
      funext a
      exact congrFun (congrFun hz a.1) a.2
    have hBJ(i:I)(hi:i∈J):T.beta B i=0:=by
      have hh:=congrFun (LinearMap.mem_ker.mp hx) (⟨i,hi⟩:↥J)
      change (betaRows T J).mulVec x ⟨i,hi⟩=0 at hh
      rwa [betaRows_mulVec] at hh
    let M:=maskRowsPoly T (Finset.univ\J)
    obtain ⟨p,hp,hOpen⟩:=polynomial_column_span_open M
    obtain ⟨eta,hη,c,u0,hc,⟨src⟩⟩:=normalized_source_polynomially_dense hm hi hAtoms p hp
    have hInj:Function.Injective (specializedMatrix M eta).mulVecLin:=by
      apply LinearMap.ker_eq_bot.mp
      apply (Submodule.eq_bot_iff _).mpr
      intro u hu
      have hu0:(specializedMatrix M eta).mulVec u=0:=LinearMap.mem_ker.mp hu
      by_contra hn
      apply hB0
      apply src.hnz u hn B
      intro i
      by_cases hj:i∈J
      · rw [T.rescaleU_beta,hBJ i hj,mul_zero]
      · have hk:i∈Finset.univ\J:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩
        have hh:=congrFun hu0 (⟨i,hk⟩:↥(Finset.univ\J))
        change (specializedMatrix (maskRowsPoly T (Finset.univ\J)) eta).mulVec u ⟨i,hk⟩=0 at hh
        rw [specialized_maskRows_mulVec] at hh
        rw [T.rescaleU_mask,hh,mul_zero,zero_mul]
    have hsp:Module.finrank K (specializedMatrix M eta).mulVecLin.range=3:=by
      have hh:=(specializedMatrix M eta).mulVecLin.finrank_range_add_finrank_ker
      rw [LinearMap.ker_eq_bot.mpr hInj,finrank_bot,add_zero,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
      exact hh
    have hdim:=hOpen eta hη
    change Module.finrank K (Submodule.span K (Set.range (specializedMatrix M eta).col))=
      Module.finrank (SourceField K) (Submodule.span (SourceField K) (Set.range (symbolicMatrix M).col)) at hdim
    rw [Matrix.finrank_span_range_col,Matrix.finrank_span_range_col,
      ←Matrix.finrank_range_mulVecLin,←Matrix.finrank_range_mulVecLin,hsp] at hdim
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have hh:=(symbolicMatrix M).mulVecLin.finrank_range_add_finrank_ker
    rw [←hdim,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change Module.finrank (SourceField K) (symbolicMatrix (maskRowsPoly T (Finset.univ\J))).mulVecLin.ker=0
    change 3+Module.finrank (SourceField K) (symbolicMatrix (maskRowsPoly T (Finset.univ\J))).mulVecLin.ker=3 at hh
    omega

set_option pp.fullNames true
#print axioms betaRows_mulVec
#print axioms specialized_maskRows_mulVec
#print axioms symbolic_support_dichotomy
end M3Integration
