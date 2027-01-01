import RegularQ5ExtraMoment
/-! Correct a physical outer test by an eta-column so that the single
omitted extra coefficient vanishes. The correction does not affect
either original response because every response kills eta. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def extraCorrectedTest (U:Matrix (Fin 3) (Fin 3) K) (eta theta s:Fin 3→K):
    (Fin 3→K)→ₗ[K]Matrix (Fin 3) (Fin 3) K where
  toFun p:=Matrix.vecMulVec theta p-
    (dotProduct p (U.mulVec theta)/dotProduct s (U.mulVec eta))•Matrix.vecMulVec eta s
  map_add' p q:=by
    simp only [Matrix.vecMulVec_add,add_dotProduct,add_div,add_smul]
    abel
  map_smul' t p:=by
    rw [Matrix.vecMulVec_smul,smul_dotProduct,smul_eq_mul,mul_div_assoc,←smul_smul,smul_sub]
    rfl

theorem extraCorrectedTest_mul
    (U B:Matrix (Fin 3) (Fin 3) K) (eta theta s p:Fin 3→K) (hB:B.mulVec eta=0):
    B*extraCorrectedTest U eta theta s p=Matrix.vecMulVec (B.mulVec theta) p:=by
  change B*(Matrix.vecMulVec theta p-(_ :K)•Matrix.vecMulVec eta s)=_
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_vecMulVec,Matrix.mul_vecMulVec,hB,Matrix.zero_vecMulVec,smul_zero,sub_zero]

theorem extraCorrectedTest_alpha_zero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a s sOld theta:Fin 3→K) (ha:a≠0) (hsOld:sOld≠0) (hsa:dotProduct s a=0)
    (G:Finset I) (e:I) (heG:e∉G)
    (hsEta:dotProduct s ((T.U e).mulVec eta)≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a sOld)).card=3)
    (hcover:∀ i∉G,i≠e→i∈activeSlice T (Matrix.vecMulVec a sOld))
    (p:(dotLin a).ker) (i:I) (hi:i∉G):
    T.alpha (extraCorrectedTest (T.U e) eta theta s p.val) i=0:=by
  let c:=dotProduct p.val ((T.U e).mulVec theta)/dotProduct s ((T.U e).mulVec eta)
  change T.alphaLin (Matrix.vecMulVec theta p.val-c•Matrix.vecMulVec eta s) i=0
  rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,MatrixTape.alphaLin_apply,MatrixTape.alphaLin_apply,smul_eq_mul]
  simp only [alpha_outer_eval,←Matrix.dotProduct_mulVec]
  by_cases hie:i=e
  · subst i
    dsimp [c]
    rw [div_mul_cancel₀ _ hsEta,sub_self]
  · have hU:=rankOne_support3_bank h a sOld ha hsOld (by simp) h3
    obtain ⟨r,hr⟩:=pointBank_outer_exists a (T.U i) (hU ▸ activeU_mem T _ i (hcover i hi hie))
    have hpa:dotProduct p.val a=0:=by rw [dotProduct_comm];exact p.property
    rw [hr,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec,dotProduct_smul,dotProduct_smul,hpa,hsa,smul_zero,smul_zero,mul_zero,sub_self]

theorem partial_native_arbitrary_matrix
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta:Fin 3→K) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (u:Fin 3→K) (A:Matrix (Fin 3) (Fin 3) K) (w:partialSecondConductor T eta G)
    (hA:∀ i∉G,T.alpha A i=0):
    (∑ i:G,(T.alpha A i.val*T.maskLin eta u i.val*w.val i)•T.W i.val)=
      (PartialRep T eta G hB u w).val*A:=by
  have hh:=complement_native_product h G A (PartialRep T eta G hB u w).val (fun i hi=>Or.inl (hA i hi))
  change (∑ i:G,(T.alpha A i.val*T.beta (PartialRep T eta G hB u w).val i.val)•T.W i.val)=_ at hh
  simp_rw [partialRep_beta,mul_assoc] at hh ⊢
  exact hh

def retainedAlphaMomentMap
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta u:Fin 3→K) (G:Finset I):
    Matrix (Fin 3) (Fin 3) K→ₗ[K](G→K) where
  toFun A:=fun i=>T.maskLin eta u i.val*T.alpha A i.val
  map_add' A B:=by
    funext i
    change T.maskLin eta u i.val*T.alphaLin (A+B) i.val=_
    rw [map_add,Pi.add_apply,MatrixTape.alphaLin_apply,MatrixTape.alphaLin_apply,mul_add]
    rfl
  map_smul' t A:=by
    funext i
    change T.maskLin eta u i.val*T.alphaLin (t•A) i.val=_
    rw [map_smul,Pi.smul_apply,MatrixTape.alphaLin_apply]
    change T.maskLin eta u i.val*(t*T.alpha A i.val)=t*(T.maskLin eta u i.val*T.alpha A i.val)
    ring

theorem exact_extra_moment_general
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a k:Fin 3→K) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (u:Fin 3→K) (A:(dotLin a).ker→ₗ[K]Matrix (Fin 3) (Fin 3) K)
    (hA:∀ p:(dotLin a).ker,∀ i∉G,T.alpha (A p) i=0)
    (hResponse:∀ p:(dotLin a).ker,∀ w:partialSecondConductor T eta G,(PartialRep T eta G hB u w).val*A p=0)
    (hker:(partialSecondSpanMap T eta G).ker=(retainedMomentMap T eta k G).range)
    (hm:∀ i∈G,T.maskLin eta k i≠0) (hinj:Function.Injective ((supportRestrict G).comp (T.maskLin eta))):
    ∃ L:(dotLin a).ker→ₗ[K](Fin 3→K),∀ p:(dotLin a).ker,∀ i:G,
      T.maskLin eta u i.val*T.alpha (A p) i.val=T.maskLin eta k i.val*T.maskLin eta (L p) i.val:=by
  let E:=(retainedAlphaMomentMap T eta u G).comp A
  have hE(p:(dotLin a).ker):E p∈(partialSecondSpanMap T eta G).ker:=by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro w
    have hh:=partial_native_arbitrary_matrix h eta G hB u (A p) w (hA p)
    rw [hResponse p w] at hh
    change (∑ i:G,(T.maskLin eta u i.val*T.alpha (A p) i.val*w.val i)•T.W i.val)=0
    simpa [mul_comm,mul_left_comm,mul_assoc] using hh
  let M:=retainedMomentMap T eta k G
  let Q:=LinearEquiv.ofInjective M (retainedMomentMap_injective T eta k G hm hinj)
  let L:=Q.symm.toLinearMap.comp (E.codRestrict M.range (fun p=>hker ▸ hE p))
  refine ⟨L,fun p i=>?_⟩
  have hh:=congrArg Subtype.val (Q.apply_symm_apply ((E.codRestrict M.range (fun p=>hker ▸ hE p)) p))
  have hh':M (L p)=E p:=hh
  have he:=congrFun hh' i
  exact he.symm

#print axioms extraCorrectedTest_mul
#print axioms extraCorrectedTest_alpha_zero
#print axioms partial_native_arbitrary_matrix
#print axioms exact_extra_moment_general
end M3Atoms
