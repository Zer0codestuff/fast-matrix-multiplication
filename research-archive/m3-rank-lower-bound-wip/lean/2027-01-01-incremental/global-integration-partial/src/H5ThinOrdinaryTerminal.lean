import H5RootTestRelease
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Multiset.Count

/-! Any rowbank-thin ordinary V-space forces all five distinct
roots to be active low. This contradicts at most four low
directions, independently of the shape of the ordinary V-space. -/
noncomputable section
namespace M3Integration
open Classical Module Polynomial
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor
variable {F I:Type*} [Field F] [IsAlgClosed F] [Fintype I] [DecidableEq I]

theorem quintic_distinct_root_count (b:Fin 6→F) (h5:b 5≠0)
    (hSimple:∀z:F,(quinticPoly b).eval z=0→(quarticPoly (quinticRootCoeffs z b)).eval z≠0):
    (quinticPoly b).roots.toFinset.card=5 := by
  let p:=quinticPoly b
  have hp:p≠0:=quinticPoly_nonzero b (fun hz=>h5 (congrFun hz 5))
  have hnd:p.roots.Nodup:=by
    apply Multiset.nodup_iff_count_eq_one.mpr
    intro z hz
    have hz0:p.eval z=0:=(Polynomial.mem_roots hp).mp hz
    rw [Polynomial.count_roots]
    exact quintic_root_own_simple b z hz0 (hSimple z hz0)
  rw [Multiset.toFinset_card_of_nodup hnd,←(IsAlgClosed.splits p).natDegree_eq_card_roots]
  exact quinticPoly_natDegree_five b h5

theorem h5_thin_ordinary_impossible
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    {n:Nat} (C:Fin 5→MatThree F) (hCI:LinearIndependent F C)
    (r:Fin 7→Fin 3→F) (G:MatThree F) (hG:G.det≠0)
    (A:(Fin 3→F)≃ₗ[F](Fin 3→F)) (hA:∀x,G.mulVec (A x)=x)
    (hC:∀j,G*C j=movingHankelFiveTests r j)
    (g:I→Fin n) (w:I→F) (t:Fin n→F) (ht:Function.Injective t)
    (hCoeff:∀p,T.gamma (C p)=conicWord g w t p)
    (N:H5LeftNullData r)
    (low:Finset (Fin n)) (hlow:low.card≤4)
    (hHigh:∀j∉low,∃v:MatThree F,∀i,g i=j→w i≠0→T.U i∈F∙v)
    (S E:Submodule F (MatThree F)) (extra:Finset I)
    (hOrd:∀i,w i≠0→(quinticPoly N.b).eval (t (g i))≠0→i∉extra→T.V i∈S)
    (hExtra:∀i∈extra,T.U i∈E)
    (hDisj:∀z:F,(quinticPoly N.b).eval z=0→E⊓(rootColumnBankLin (A (affineQuad z))).range=⊥)
    (hDisjInf:E⊓(rootColumnBankLin (A (Pi.single 2 1))).range=⊥)
    (hMeet:∀s:Fin 3→F,s≠0→Module.finrank F (S⊓(rootRowBankLin s).range:Submodule F (MatThree F))≤1):False := by
  have h5:N.b 5≠0:=fun hz=>infinity_group_root_impossible T h C hCI r G hG A hA hC g w t hCoeff N hz
    S E extra hOrd hExtra hDisjInf hMeet
  have hAll(z:F)(hz:(quinticPoly N.b).eval z=0):∃j∈low,t j=z∧(quarticPoly (quinticRootCoeffs z N.b)).eval z≠0:=
    fin_group_root_active_low T h C hCI r G hG A hA hC g w t ht hCoeff N z hz low hHigh
      S E extra hOrd hExtra (hDisj z hz) hMeet
  have hRoots:=quintic_distinct_root_count N.b h5 (fun z hz=>by obtain ⟨j,hj,he,hq⟩:=hAll z hz;exact hq)
  have hp:quinticPoly N.b≠0:=quinticPoly_nonzero N.b N.hb
  have hsub:(quinticPoly N.b).roots.toFinset⊆low.image t:=by
    intro z hz
    have hz0:=(Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp hz)
    obtain ⟨j,hj,he,hq⟩:=hAll z hz0
    exact Finset.mem_image.mpr ⟨j,hj,he⟩
  have hh:=Finset.card_le_card hsub
  rw [hRoots,Finset.card_image_of_injective low ht] at hh
  omega

set_option pp.fullNames true
#print axioms quintic_distinct_root_count
#print axioms h5_thin_ordinary_impossible
end M3Integration
