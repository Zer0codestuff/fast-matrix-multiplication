import HankelDefectGroup
import ConicDefectRelation
import ConicDefectGroupRank
import NativeConicScalarRelease
import NativeHankelZeroDefect16

/-! Native canonical symmetric E5, n16, one quotient defect. The
exceptional corrected group loses one effective slot; regular groups
remain literal, and groupwise rank saturation excludes the tape. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

theorem canonical_hankel_oneDefect16_impossible
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I=21)
    (hnone:∀ G:Finset I,¬ CAtom T G)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b:I→Fin 3→K)
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (affineQuad (t (g i))) (b i))
    (ht:Function.Injective t) (hn:7≤n) (hact:∀ j:Fin n,∃ i:I,g i=j ∧ w i≠0)
    (hs:(activeConicSupport w).card=16)
    (C:Fin 5→MatThree K) (hC:∀ p,T.gamma (C p)=conicWord g w t p)
    (hCmem:∀ p,C p∈hankelBank K)
    (j:I) (hj:w j≠0) (k:I→K)
    (q0:Fin 3) (hbad:Matrix.vecMulVec (affineQuad (t (g j))) (fun s=>T.V j q0 s)∉hankelBank K)
    (hProj:∀ i,w i≠0→∀ q:Fin 3,
      Matrix.vecMulVec (affineQuad (t (g i))) (fun s=>T.V i q s)-
      k i • Matrix.vecMulVec (affineQuad (t (g j))) (fun s=>T.V j q s)∈hankelBank K) : False := by
  classical
  have hm:=exact_length21_minimal hT (by decide) (by decide) (by decide) hi.le
  have hpoint:=strong_pointCapacity hT (by decide) (by decide) (by decide) hi.le
  let j0:=g j
  obtain ⟨hkj,hk,c,hV⟩:=canonical_one_defect_group T g w t ht j hj k q0 hbad hProj
  obtain ⟨X,hX,hstar⟩:=hankel_bad_fibre_has_normal (t j0) (T.V j) q0 hbad
  have hw:T.gamma (C 0)=w := by rw [hC];funext i;simp [conicWord]
  have hRel:=canonical_conic_defect_relation T hT g w k t b c j0 (T.V j)
    hU hV hk (C 0) (hCmem 0) hw X hX hstar
  let T':=correctedConicTape T g w t c
  have hCB:=corrected_conic_native_tests T hT g w k t b c j0 (T.V j) hU hV hk hRel C hC
  let A:(Fin 3→K)≃ₗ[K](Fin 3→K):=LinearEquiv.refl K _
  have hU':∀ i,w i≠0→T'.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i):=hU
  have hV':∀ i,w i≠0→T'.V i=Matrix.vecMulVec (c i) (A (affineQuad (t (g i)))) := by
    intro i hi
    change (if w i≠0 then Matrix.vecMulVec (c i) (affineQuad (t (g i))) else T.V i)=_
    rw [if_pos hi];rfl
  have hC':∀ p,T'.gamma (C p)=conicWord g w t p:=hC
  obtain ⟨ell,hell⟩:=native_nine_scalar_moments_of_CB T' g w t b c A A hU' hV' C hC' hCB
  let M:=groupInnerMatrix g w b c
  have hVliteral(i:I)(hi:w i≠0)(hne:g i≠j0):T.V i=Matrix.vecMulVec (c i) (A (affineQuad (t (g i)))) := by
    by_cases hki:k i=0
    · simpa [hki,A] using hV i hi
    · exact False.elim (hne (hk i hi hki))
  have hb(i:I)(hi:w i≠0):b i≠0 := by
    intro hb0
    apply hm.no_zero_product i
    intro p q q' s s' p'
    rw [hU i hi,hb0,Matrix.vecMulVec_zero]
    simp
  have hc(i:I)(hi:w i≠0)(hne:g i≠j0):c i≠0 := by
    intro hc0
    apply hm.no_zero_product i
    intro p q q' s s' p'
    rw [hVliteral i hi hne,hc0,Matrix.zero_vecMulVec]
    simp
  by_cases hn9:n≤9
  · let S:=K∙(1:MatThree K)
    have hMom(e:Fin n):∑ j,(t j)^e.val • M j∈S := by
      rw [←show (Fin.castLE hn9 e).val=e.val by rfl,hell]
      exact Submodule.smul_mem S _ (Submodule.mem_span_singleton_self _)
    have h:=vector_moments_in_submodule t ht M S hMom
    let j1:Fin n:=if j0=⟨0,by omega⟩ then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have hj1:j1≠j0 := by
      by_cases he:j0=(⟨0,by omega⟩:Fin n)
      · rw [show j1=⟨1,by omega⟩ from if_pos he,he]
        intro hz
        have hh:=congrArg Fin.val hz
        norm_num at hh
      · exact fun hz=>he (hz.symm.trans (if_neg he))
    obtain ⟨l,hl⟩:=Submodule.mem_span_singleton.mp (h j1)
    obtain ⟨G,hG⟩:=scalar_inner_group_atom_local T hm hpoint g w t b c A A hU j1
      (fun i hi hg=>hVliteral i hi (fun hh=>hj1 (hg.symm.trans hh))) (hact j1) l hl.symm
    exact hnone G hG
  · obtain ⟨L,hL⟩:=native_conic_moment_gauge_invertible_of_CB T' g w t b c ht (by omega) hact A A hU' hV' C hC' hCB ell hell
    have hId:=conic_moments_block_identity t M ell hell L hL
    let m:=discountedGroupCount g w j0
    have hdisc:=corrected_group_rank_discount g w k b c j0 hk hRel ⟨j,hj,hkj⟩ hb
    have hm':∀ j,0<m j ∧ (M j).rank≤m j := by
      intro j
      by_cases he:j=j0
      · subst j
        change 0<discountedGroupCount g w j0 j0 ∧ (M j0).rank≤discountedGroupCount g w j0 j0
        simp [discountedGroupCount,M]
        exact ⟨by omega,hdisc.2⟩
      · obtain ⟨i,hi,hw⟩:=hact j
        have hp:0<(activeConicGroup g w j).card:=Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hw⟩⟩
        exact ⟨by simpa [m,discountedGroupCount,he] using hp,by simpa [M,m,discountedGroupCount,he] using groupInnerMatrix_rank_le_card g w b c j⟩
    have hSum:∑ j,m j=15:=discountedGroupCount_sum g w j0 (by omega) hs
    exact conic_group_rank_saturation_impossible t ht (by omega) L.symm M m hm' hSum hId
      (fun H hH=>discounted_singleton_capacity T g w t b c A j0 hact hU hc H 3 (exact_native_row_point T hT hi.le H hH))
      (fun H hH=>discounted_singleton_capacity T g w t b c A j0 hact hU hc H 8 (exact_native_row_plane T hT hi.le H hH))

set_option pp.fullNames true
#print axioms canonical_hankel_oneDefect16_impossible
end M3Integration
