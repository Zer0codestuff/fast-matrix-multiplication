import NativeHankelDefectOne16
import NativeMatchedGauge

/-! Full symmetric Hankel fixed all-low n16 branch, including genuine
nonzero defect and transport from an arbitrary matched physical gauge.
No nonsymmetric E or n17 claim here. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

theorem canonical_hankel_symmetric16_impossible
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I=21)
    (hnone:∀ G:Finset I,¬ CAtom T G)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b:I→Fin 3→K)
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (affineQuad (t (g i))) (b i))
    (ht:Function.Injective t) (hn:7≤n) (hact:∀ j:Fin n,∃ i:I,g i=j ∧ w i≠0)
    (hs:(activeConicSupport w).card=16) (hE:supported T (activeConicSupport w) (hankelBank K))
    (C:Fin 5→MatThree K) (hC:∀ p,T.gamma (C p)=conicWord g w t p)
    (hCmem:∀ p,C p∈hankelBank K) : False := by
  classical
  let G:=activeConicSupport w
  let a:I→Fin 3→K:=fun i=>affineQuad (t (g i))
  have hU':∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i):=fun i hi=>hU i (Finset.mem_filter.mp hi).2
  rcases restricted_split_low_defect_one T hT (hankelBank K) G hE a b hU'
      (by change (activeConicSupport w).card≤Fintype.card (Fin 3)*Module.finrank K (hankelBank K)+1
          rw [hs,hankelBank_finrank,Fintype.card_fin]) with hf | hd
  · let c:I→Fin 3→K:=fun i q=>T.V i q 0
    have hV':∀ i∈G,T.V i=Matrix.vecMulVec (c i) (a i) := by
      intro i hiG
      ext q s
      have h:=congrFun (hankel_fibre_row (t (g i)) _ (hf i hiG q)) s
      simpa [Matrix.vecMulVec_apply,c,a,Pi.smul_apply,smul_eq_mul] using h
    exact native_hankel_zeroDefect16_impossible T hT hi G hs hE a b c hU' hV' (fun i _=>by
      rw [show a i=binaryQuadratic 1 (t (g i)) by rw [binaryQuadratic_affine_eq]]
      exact quadratic_dyad_hankel 1 (t (g i)))
  · obtain ⟨j,hj,k,hbad,hProj⟩:=hd
    obtain ⟨q0,hq0⟩:=hbad
    exact canonical_hankel_oneDefect16_impossible T hT hi hnone g w t b hU ht hn hact hs C hC hCmem
      j (Finset.mem_filter.mp hj).2 k q0 hq0 (fun i hi q=>hProj i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩) q)

theorem matchedHankelTape_atom_transport
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K)) (G:Finset I)
    (h:CAtom (matchedHankelTape T A B) G) : CAtom T G := by
  classical
  obtain ⟨hcard,a,r,ha,hr,hG⟩:=h
  refine ⟨hcard,A a,B r,fun hz=>ha (A.injective (hz.trans (map_zero A).symm)),
    fun hz=>hr (B.injective (hz.trans (map_zero B).symm)),?_⟩
  have he:activeSlice (matchedHankelTape T A B) (Matrix.vecMulVec a r)=activeSlice T (Matrix.vecMulVec (A a) (B r)) := by
    ext i
    simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [matchedHankelTape_gamma,dyadGauge_outer]
  exact he.symm.trans hG

theorem fixed_allLow_matchedHankel16_impossible
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I=21)
    (hnone:∀ G:Finset I,¬ CAtom T G)
    (E:Submodule K (MatThree K))
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b:I→Fin 3→K) (hE:supported T (activeConicSupport w) E)
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hBank:E=(hankelBank K).map (dyadGauge A B).toLinearMap)
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i))
    (ht:Function.Injective t) (hn:7≤n) (hact:∀ j:Fin n,∃ i:I,g i=j ∧ w i≠0)
    (hs:(activeConicSupport w).card=16)
    (C:Fin 5→MatThree K) (hC:∀ p,T.gamma (C p)=conicWord g w t p)
    (hCmem:∀ p,C p∈E) : False := by
  classical
  let T':=matchedHankelTape T A B
  have hT':T'.BrentExact:=matchedHankelTape_exact T hT A B
  have hnone':∀ G:Finset I,¬CAtom T' G:=fun G h=>hnone G (matchedHankelTape_atom_transport T A B G h)
  have hU':∀ i,w i≠0→T'.U i=Matrix.vecMulVec (affineQuad (t (g i))) (b i) := by
    intro i hi
    change gaugeMatrix A.symm*T.U i=_
    rw [hU i hi,Matrix.mul_vecMulVec,gaugeMatrix_mulVec,A.symm_apply_apply]
  have hE':supported T' (activeConicSupport w) (hankelBank K) := by
    intro C hC i hiG
    rw [matchedHankelTape_gamma]
    apply hE _ _ i hiG
    rw [hBank]
    exact ⟨C,hC,rfl⟩
  let C':Fin 5→MatThree K:=fun p=>(dyadGauge A B).symm (C p)
  have hC':∀ p,T'.gamma (C' p)=conicWord g w t p := by
    intro p
    funext i
    rw [matchedHankelTape_gamma]
    change T.gamma (dyadGauge A B ((dyadGauge A B).symm (C p))) i=_
    rw [LinearEquiv.apply_symm_apply,hC]
  have hm':∀ p,C' p∈hankelBank K := by
    intro p
    have h:=hCmem p
    rw [hBank] at h
    obtain ⟨D,hD,he⟩:=h
    change dyadGauge A B D=C p at he
    change (dyadGauge A B).symm (C p)∈hankelBank K
    rw [←he,LinearEquiv.symm_apply_apply]
    exact hD
  exact canonical_hankel_symmetric16_impossible T' hT' hi hnone' g w t b hU' ht hn hact hs hE' C' hC' hm'

set_option pp.fullNames true
#print axioms canonical_hankel_symmetric16_impossible
#print axioms matchedHankelTape_atom_transport
#print axioms fixed_allLow_matchedHankel16_impossible
end M3Integration
