import H5FibreRank
import H5RootNativeTest

/-! The single left-null word gives the actual exceptional quintic
and, by a synthetic root division, a rank-one native quartic test. -/
noncomputable section
namespace M3Integration
open Classical Module Polynomial
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

def quinticPoly (b:Fin 6→F):F[X]:=∑j:Fin 6,C (b j)*X^j.val
def quarticPoly (q:Fin 5→F):F[X]:=∑j:Fin 5,C (q j)*X^j.val

theorem quinticPoly_coeff (b:Fin 6→F) (j:Fin 6):(quinticPoly b).coeff j.val=b j := by
  rw [quinticPoly,Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_C_mul_X_pow,Fin.val_inj]

theorem quinticPoly_eval (b:Fin 6→F) (t:F):(quinticPoly b).eval t=∑j:Fin 6,b j*t^j.val := by
  simp only [quinticPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

theorem quarticPoly_eval (q:Fin 5→F) (t:F):(quarticPoly q).eval t=∑j:Fin 5,q j*t^j.val := by
  simp only [quarticPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

theorem quinticPoly_nonzero (b:Fin 6→F) (hb:b≠0):quinticPoly b≠0 := by
  intro hz
  apply hb
  funext j
  rw [←quinticPoly_coeff b j,hz,coeff_zero]
  rfl

theorem quinticPoly_natDegree_le (b:Fin 6→F):(quinticPoly b).natDegree≤5 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [quinticPoly,Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero (fun j _=>by simp [Polynomial.coeff_C_mul_X_pow,show k≠j.val from by omega])

theorem quinticPoly_natDegree_five (b:Fin 6→F) (hb:b 5≠0):
    (quinticPoly b).natDegree=5 := by
  have hc:(quinticPoly b).coeff 5≠0:=by rwa [←show (5:Fin 6).val=5 from rfl,quinticPoly_coeff]
  exact le_antisymm (quinticPoly_natDegree_le b) (Polynomial.le_natDegree_of_ne_zero hc)

theorem quintic_root_division (b:Fin 6→F) (t:F)
    (ht:(quinticPoly b).eval t=0):
    quinticPoly b=(X-C t)*quarticPoly (quinticRootCoeffs t b) := by
  rw [quinticPoly_eval] at ht
  let q:=quinticRootCoeffs t b
  have hb:=quinticRootCells t b ht
  change quinticPoly b=(X-C t)*quarticPoly q
  simp only [quinticPoly,quarticPoly,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change C (b 0)*X^0+(C (b 1)*X^1+(C (b 2)*X^2+(C (b 3)*X^3+(C (b 4)*X^4+C (b 5)*X^5))))=
    (X-C t)*(C (q 0)*X^0+(C (q 1)*X^1+(C (q 2)*X^2+(C (q 3)*X^3+C (q 4)*X^4))))
  rw [hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2.1,hb.2.2.2.2.2]
  simp only [map_sub,map_mul,map_neg]
  ring

theorem quintic_root_other_vanish (b:Fin 6→F) (t x:F)
    (ht:(quinticPoly b).eval t=0) (hx:(quinticPoly b).eval x=0) (hne:x≠t):
    (quarticPoly (quinticRootCoeffs t b)).eval x=0 := by
  rw [quintic_root_division b t ht,eval_mul,eval_sub,eval_X,eval_C] at hx
  exact (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hne)

theorem quintic_root_own_simple (b:Fin 6→F) (t:F)
    (ht:(quinticPoly b).eval t=0) (hq:(quarticPoly (quinticRootCoeffs t b)).eval t≠0):
    (quinticPoly b).rootMultiplicity t=1 := by
  rw [quintic_root_division b t ht, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero t) (fun hz=>hq (by rw [hz,eval_zero]))),
    Polynomial.rootMultiplicity_X_sub_C_self, Polynomial.rootMultiplicity_eq_zero hq,add_zero]

theorem quintic_infinity_quartic (b:Fin 6→F) (hb:b 5=0):
    quarticPoly (fun j=>b (Fin.castLE (by decide:5≤6) j))=quinticPoly b := by
  simp [quarticPoly,quinticPoly,Fin.sum_univ_succ,hb]

structure H5LeftNullData (r:Fin 7→Fin 3→F) where
  b:Fin 6→F
  hb:b≠0
  h0:∀s:Fin 3,∑j:Fin 6,b j*r (Fin.castLE (by decide:6≤7) j) s=0
  h1:∀s:Fin 3,∑j:Fin 6,b j*r ⟨j.val+1,by omega⟩ s=0
  hExceptional:∀t:F,veronese6 t∈(movingHankel6 r).mulVecLin.range↔(quinticPoly b).eval t=0

theorem rank_five_left_null (r:Fin 7→Fin 3→F) (hr:(movingHankel6 r).rank=5):
    Nonempty (H5LeftNullData r) := by
  let R:=(movingHankel6 r).mulVecLin.range
  have hR:Module.finrank F R=5:=by rw [Matrix.finrank_range_mulVecLin,hr]
  have hneq:R≠⊤:=by intro hz;rw [hz,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin] at hR;omega
  obtain ⟨x,hx⟩:∃ x:Fin 6→F,x∉R:=by
    by_contra! h
    exact hneq (top_le_iff.mp (fun _ _=>h _))
  obtain ⟨l,hl,hker⟩:=Submodule.exists_le_ker_of_notMem hx
  have hl0:l≠0:=by intro hz;apply hl;rw [hz];rfl
  let b:Fin 6→F:=fun j=>l (Pi.single j 1)
  have he(v:Fin 6→F):l v=dotProduct b v:=by
    have hh:(∑j:Fin 6,v j • Pi.single j (1:F))=v:=by
      funext j;simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
    calc
      l v=l (∑j:Fin 6,v j • Pi.single j (1:F)):=congrArg l hh.symm
      _=dotProduct b v:=by
        rw [map_sum]
        simp [b,dotProduct,map_smul,smul_eq_mul,mul_comm]
  have hb:b≠0:=by
    intro hz
    apply hl0
    apply LinearMap.ext
    intro v
    change l v=0
    rw [he,hz,zero_dotProduct]
  have hKl:Module.finrank F l.ker=5:=by
    have hh:=l.finrank_range_add_finrank_ker
    have hsurj:Function.Surjective l:=LinearMap.surjective_of_ne_zero hl0
    rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,Module.finrank_self,finrank_fintype_fun_eq_card,
      Fintype.card_fin] at hh
    omega
  have hE:R=l.ker:=Submodule.eq_of_le_of_finrank_le hker (by rw [hKl,hR])
  have hcol(j:Fin 2×Fin 3):l ((movingHankel6 r).mulVec (Pi.single j 1))=0:=
    LinearMap.mem_ker.mp (hker ⟨Pi.single j 1,rfl⟩)
  refine ⟨⟨b,hb,?_,?_,?_⟩⟩
  · intro s
    have hh:=hcol (0,s)
    rw [he,Matrix.mulVec_single_one] at hh
    change (∑j:Fin 6,b j*r (Fin.castLE (by decide:6≤7) j) s)=0 at hh
    exact hh
  · intro s
    have hh:=hcol (1,s)
    rw [he,Matrix.mulVec_single_one] at hh
    simpa [dotProduct,movingHankel6,Matrix.col] using hh
  · intro t
    change veronese6 t∈R↔_
    rw [hE,LinearMap.mem_ker,he,quinticPoly_eval]
    rfl

set_option pp.fullNames true
#print axioms quinticPoly_coeff
#print axioms quinticPoly_eval
#print axioms quarticPoly_eval
#print axioms quinticPoly_nonzero
#print axioms quinticPoly_natDegree_five
#print axioms quintic_root_division
#print axioms quintic_root_other_vanish
#print axioms quintic_root_own_simple
#print axioms quintic_infinity_quartic
#print axioms rank_five_left_null
end M3Integration
