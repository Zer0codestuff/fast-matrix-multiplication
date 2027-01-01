import H5LeftNull
import H5RootGroupTerminal

/-! All short-Hankel roots must be simple active low directions
when ordinary V lies in a rowbank-thin literal bank. The optional
extra group is deleted by a columnbank-injective quotient. The
projective infinity root is excluded separately. -/
noncomputable section
namespace M3Integration
open Classical Module Polynomial
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

theorem root_test_ungauge (G:MatThree F) (hG:G.det≠0)
    (A:(Fin 3→F)≃ₗ[F](Fin 3→F)) (hA:∀x,G.mulVec (A x)=x)
    (D:MatThree F) (x s:Fin 3→F) (hD:G*D=Matrix.vecMulVec x s):
    D=Matrix.vecMulVec (A x) s := by
  have he:G*D=G*Matrix.vecMulVec (A x) s:=by rw [hD,Matrix.mul_vecMulVec,hA]
  have hh:=congrArg (fun M:MatThree F=>G⁻¹*M) he
  rwa [←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG),Matrix.one_mul,Matrix.one_mul] at hh

theorem fin_group_root_active_low
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    {n:Nat} (C:Fin 5→MatThree F) (hCI:LinearIndependent F C)
    (r:Fin 7→Fin 3→F) (G:MatThree F) (hG:G.det≠0)
    (A:(Fin 3→F)≃ₗ[F](Fin 3→F)) (hA:∀x,G.mulVec (A x)=x)
    (hC:∀j,G*C j=movingHankelFiveTests r j)
    (g:I→Fin n) (w:I→F) (t:Fin n→F) (ht:Function.Injective t)
    (hCoeff:∀p,T.gamma (C p)=conicWord g w t p)
    (N:H5LeftNullData r) (z:F) (hz:(quinticPoly N.b).eval z=0)
    (low:Finset (Fin n)) (hHigh:∀j∉low,∃v:MatThree F,∀i,g i=j→w i≠0→T.U i∈F∙v)
    (S E:Submodule F (MatThree F)) (extra:Finset I)
    (hOrd:∀i,w i≠0→(quinticPoly N.b).eval (t (g i))≠0→i∉extra→T.V i∈S)
    (hExtra:∀i∈extra,T.U i∈E)
    (hDisj:E⊓(rootColumnBankLin (A (affineQuad z))).range=⊥)
    (hMeet:∀s:Fin 3→F,s≠0→Module.finrank F (S⊓(rootRowBankLin s).range:Submodule F (MatThree F))≤1):
    ∃ j∈low,t j=z∧(quarticPoly (quinticRootCoeffs z N.b)).eval z≠0 := by
  have hz':∑j:Fin 6,N.b j*z^j.val=0:=by rwa [←quinticPoly_eval]
  obtain ⟨D,hD,⟨s,hs⟩,hGamma⟩:=quartic_native_root_test_nonzero T C hCI r G hC g w t hCoeff N.b N.hb z N.h0 N.h1 hz'
  let a:=A (affineQuad z)
  have he:D=Matrix.vecMulVec a s:=root_test_ungauge G hG A hA D _ s hs
  have ha:a≠0:=by
    intro hz
    apply hD
    rw [he,show a=0 from hz,Matrix.zero_vecMulVec]
  have hs0:s≠0:=by intro hz;apply hD;rw [he,hz,Matrix.vecMulVec_zero]
  let ord:=Finset.univ.filter (fun i:I=>w i≠0∧(quinticPoly N.b).eval (t (g i))≠0∧i∉extra)
  let own:=Finset.univ.filter (fun i:I=>w i≠0∧t (g i)=z∧(quarticPoly (quinticRootCoeffs z N.b)).eval z≠0)
  have hSupp(i:I)(hi:T.gamma (Matrix.vecMulVec a s) i≠0):i∈ord∨i∈extra∨i∈own:=by
    rw [←he,hGamma,←quarticPoly_eval] at hi
    have hw:w i≠0:=fun h=>hi (by rw [h,zero_mul])
    by_cases hEx:i∈extra
    · exact Or.inr (Or.inl hEx)
    by_cases hRoot:(quinticPoly N.b).eval (t (g i))=0
    · have hEq:t (g i)=z:=by
        by_contra hn
        exact hi (by rw [quintic_root_other_vanish N.b z (t (g i)) hz hRoot hn,mul_zero])
      exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw,hEq,fun hz=>hi (by rw [hEq,hz,mul_zero])⟩))
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw,hRoot,hEx⟩)
  by_contra hfail
  have hOwnLine:∃ v:MatThree F,∀i∈own,T.U i∈F∙v:=by
    by_cases hOwn:own.Nonempty
    · obtain ⟨i0,hi0⟩:=hOwn
      have hSpec: w i0≠0∧t (g i0)=z∧(quarticPoly (quinticRootCoeffs z N.b)).eval z≠0:=(Finset.mem_filter.mp hi0).2
      have hnot:g i0∉low:=by intro hh;exact hfail ⟨g i0,hh,hSpec.2.1,hSpec.2.2⟩
      obtain ⟨v,hv⟩:=hHigh (g i0) hnot
      refine ⟨v,?_⟩
      intro i hi
      have hh: w i≠0∧t (g i)=z∧(quarticPoly (quinticRootCoeffs z N.b)).eval z≠0:=(Finset.mem_filter.mp hi).2
      exact hv i (ht (hh.2.1.trans hSpec.2.1.symm)) hh.1
    · exact ⟨0,fun i hi=>False.elim (hOwn ⟨i,hi⟩)⟩
  obtain ⟨v,hv⟩:=hOwnLine
  apply root_group_projected_release T h a s ha hs0 S E (hMeet s hs0) hDisj ord extra own v hSupp _ hExtra hv
  intro i hi
  have hh: w i≠0∧(quinticPoly N.b).eval (t (g i))≠0∧i∉extra:=(Finset.mem_filter.mp hi).2
  exact hOrd i hh.1 hh.2.1 hh.2.2

theorem infinity_group_root_impossible
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    {n:Nat} (C:Fin 5→MatThree F) (hCI:LinearIndependent F C)
    (r:Fin 7→Fin 3→F) (G:MatThree F) (hG:G.det≠0)
    (A:(Fin 3→F)≃ₗ[F](Fin 3→F)) (hA:∀x,G.mulVec (A x)=x)
    (hC:∀j,G*C j=movingHankelFiveTests r j)
    (g:I→Fin n) (w:I→F) (t:Fin n→F)
    (hCoeff:∀p,T.gamma (C p)=conicWord g w t p)
    (N:H5LeftNullData r) (hInf:N.b 5=0)
    (S E:Submodule F (MatThree F)) (extra:Finset I)
    (hOrd:∀i,w i≠0→(quinticPoly N.b).eval (t (g i))≠0→i∉extra→T.V i∈S)
    (hExtra:∀i∈extra,T.U i∈E)
    (hDisj:E⊓(rootColumnBankLin (A (Pi.single 2 1))).range=⊥)
    (hMeet:∀s:Fin 3→F,s≠0→Module.finrank F (S⊓(rootRowBankLin s).range:Submodule F (MatThree F))≤1):False := by
  let q:Fin 5→F:=fun j=>N.b (Fin.castLE (by decide:5≤6) j)
  let D:MatThree F:=∑j:Fin 5,q j • C j
  have hq:q≠0:=by
    intro hz
    apply N.hb
    funext j
    fin_cases j <;> try exact hInf
    all_goals first | exact congrFun hz (0:Fin 5) | exact congrFun hz (1:Fin 5) | exact congrFun hz (2:Fin 5) | exact congrFun hz (3:Fin 5) | exact congrFun hz (4:Fin 5)
  have hD:D≠0:=by
    intro hz
    exact hq (funext fun j=>Fintype.linearIndependent_iff.mp hCI q hz j)
  have he:G*D=quarticHankelTest r q:=by
    simp [D,quarticHankelTest,Matrix.mul_sum,Matrix.mul_smul,hC]
  let a:=A (Pi.single 2 1)
  let s:Fin 3→F:=(quarticHankelTest r q).row 2
  have hGd:G*D=Matrix.vecMulVec (Pi.single 2 1) s:=he.trans (hankel_left_null_infinity_rankone r N.b N.h0 N.h1 hInf)
  have hd:D=Matrix.vecMulVec a s:=root_test_ungauge G hG A hA D _ s hGd
  have ha:a≠0:=by intro hz;apply hD;rw [hd,hz,Matrix.zero_vecMulVec]
  have hs:s≠0:=by intro hz;apply hD;rw [hd,hz,Matrix.vecMulVec_zero]
  have hGamma(i:I):T.gamma D i=w i*(quinticPoly N.b).eval (t (g i)):=by
    rw [←quintic_infinity_quartic N.b hInf,quarticPoly_eval]
    change T.gammaLin (∑j:Fin 5,q j • C j) i=_
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,MatrixTape.gammaLin_apply,hCoeff,conicWord,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  let ord:=Finset.univ.filter (fun i:I=> w i≠0∧(quinticPoly N.b).eval (t (g i))≠0∧i∉extra)
  refine root_group_projected_release T h a s ha hs S E (hMeet s hs) hDisj ord extra ∅ 0 ?_ ?_ hExtra ?_
  · intro i hi
    rw [←hd,hGamma] at hi
    by_cases hEx:i∈extra
    · exact Or.inr (Or.inl hEx)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hz=>hi (by rw [hz,zero_mul]),fun hz=>hi (by rw [hz,mul_zero]),hEx⟩)
  · intro i hi
    have hh:w i≠0∧(quinticPoly N.b).eval (t (g i))≠0∧i∉extra:=(Finset.mem_filter.mp hi).2
    exact hOrd i hh.1 hh.2.1 hh.2.2
  · simp

set_option pp.fullNames true
#print axioms root_test_ungauge
#print axioms fin_group_root_active_low
#print axioms infinity_group_root_impossible
end M3Integration
