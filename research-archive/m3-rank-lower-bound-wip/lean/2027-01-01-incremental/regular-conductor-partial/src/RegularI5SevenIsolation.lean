import RegularI5SevenBank
/-! Final native isolation from the exact seven-label W bank. Its
annihilator has dimension four and cannot be the whole binary
Mat2 (one binary responder is present). Hence a test C0 has
C0 k≠0 and k C0=0. Two disjoint four-label right groups exhaust all
but one remaining coordinate, so a native B=k⊗h annihilating the
two group directions forces that single retained U into the omitted
physical plane, contradiction. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem fzero_seven_annihilator_has_special_test
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (S:Finset I) (i:I) (hi:i∈S)
    (hW:Module.finrank K (labelSpan (K:=K) T.W S)=5)
    (hPoint:rowOnlyBank (P:=Fin 3) (K∙unitVec 2)≤labelSpan (K:=K) T.W S)
    (hBinary:semiHalfLeft (T.W i)≠0):
    ∃ C:Matrix (Fin 3) (Fin 3) K,
      C.mulVec (unitVec 2)≠0∧Matrix.vecMul (unitVec 2) C=0∧∀ j∈S,T.gamma C j=0:=by
  classical
  let k:=unitVec (K:=K) 2
  let W:=labelSpan (K:=K) T.W S
  let E:=traceAnnihilator W
  have hEd:Module.finrank K E=4:=by
    have hh:=finrank_traceAnnihilator W
    rw [Fintype.card_fin] at hh
    change Module.finrank K W+Module.finrank K E=9 at hh
    change Module.finrank K W=5 at hW
    omega
  have hGamma(C:Matrix (Fin 3) (Fin 3) K)(hC:C∈E)(j:I)(hj:j∈S):T.gamma C j=0:=by
    have hh:tracePairLin (T.W j) C=0:=(mem_traceAnnihilator_iff W C).mp hC _ (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩)
    rw [tracePairLin_symm] at hh
    exact hh
  have hRow(C:Matrix (Fin 3) (Fin 3) K)(hC:C∈E):Matrix.vecMul k C=0:=by
    funext j
    let x:=unitVec (K:=K) j
    have hM:Matrix.vecMulVec x k∈rowOnlyBank (K∙k):=by intro p;exact Submodule.mem_span_singleton.mpr ⟨x p,rfl⟩
    have hh:tracePairLin (Matrix.vecMulVec x k) C=0:=(mem_traceAnnihilator_iff W C).mp hC _ (hPoint hM)
    rw [tracePairLin_symm,tracePairLin_outer] at hh
    simpa [x,unitVec,dotProduct_single_one] using hh
  by_contra! hBad
  have hCol(C:Matrix (Fin 3) (Fin 3) K)(hC:C∈E):C.mulVec k=0:=by
    by_contra hn
    obtain ⟨j,hj,hnz⟩:=hBad C hn (hRow C hC)
    exact hnz (hGamma C hC j hj)
  have hE:E≤(semiBinaryLift (K:=K)).range:=by
    intro C hC
    refine ⟨semiBinaryCut C,?_⟩
    apply semiBinaryLift_cut_of_edges_zero
    · intro q
      have hh:=congrFun (hRow C hC) q
      simpa [k,unitVec,Matrix.vecMul,single_dotProduct] using hh
    · intro p
      have hh:=congrFun (hCol C hC) p
      simpa [k,unitVec,Matrix.mulVec,dotProduct_single_one] using hh
  have hd:Module.finrank K (semiBinaryLift (K:=K)).range=4:=by
    rw [LinearMap.finrank_range_of_inj semiBinaryLift_injective,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one]
  have hEq:E=(semiBinaryLift (K:=K)).range:=Submodule.eq_of_le_of_finrank_le hE (by omega)
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hBinary
  let P:Fin 2×Fin 2→K:=Pi.single p 1
  let A:=semiDualFrameTest P
  have hA:A∈E:=hEq.symm ▸ (show A∈(semiBinaryLift (K:=K)).range from ⟨fun i j=>P (j,i),rfl⟩)
  have hh:=hGamma A hA i hi
  rw [semiDualFrameTest_gamma] at hh
  exact hp (by simpa [P,single_dotProduct] using hh)

theorem I5_seven_native_isolation_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G S L M:Finset I) (hG:G.card=16) (hS:S.card=7) (hSG:S⊆G)
    (hL:L⊆G\S) (hM:M⊆G\S) (hDis:Disjoint L M)
    (hL4:4≤L.card) (hM4:4≤M.card)
    (k v w:Fin 3→K) (hk:k≠0)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hDirL:∀ i∈L,(T.V i).mulVec k∈K∙v) (hDirM:∀ i∈M,(T.V i).mulVec k∈K∙w)
    (hExt:∀ i∈G,Matrix.vecMul k (T.U i)≠0)
    (C:Matrix (Fin 3) (Fin 3) K) (hC:C.mulVec k≠0) (hRow:Matrix.vecMul k C=0)
    (hCS:∀ i∈S,T.gamma C i=0):False:=by
  classical
  let H:=G\S
  let R:=H\(L∪M)
  have hH:H.card=9:=by rw [Finset.card_sdiff_of_subset hSG,hG,hS]
  have hR:R.card≤1:=by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hL hM),Finset.card_union_of_disjoint hDis,hH]
    omega
  let N:=laneAnnihilator (K∙v⊔K∙w)
  have hN:N≠⊥:=by
    have hd:=laneAnnihilator_finrank (K∙v⊔K∙w)
    rw [Fintype.card_fin] at hd
    have hh:=Submodule.finrank_sup_add_finrank_inf_eq (K∙v) (K∙w)
    have hv:Module.finrank K (K∙v)≤1:=(finrank_span_le_card _).trans (by simp)
    have hw:Module.finrank K (K∙w)≤1:=(finrank_span_le_card _).trans (by simp)
    intro he
    change Module.finrank K N+_=3 at hd
    rw [he,finrank_bot] at hd
    omega
  obtain ⟨p,hp,hp0⟩:=(Submodule.ne_bot_iff _).mp hN
  have hpv:dotProduct p v=0:=(Submodule.mem_dualAnnihilator (dotLin p)).mp hp _ ((show K∙v≤(K∙v)⊔(K∙w) from le_sup_left) (Submodule.mem_span_singleton_self v))
  have hpw:dotProduct p w=0:=(Submodule.mem_dualAnnihilator (dotLin p)).mp hp _ ((show K∙w≤(K∙v)⊔(K∙w) from le_sup_right) (Submodule.mem_span_singleton_self w))
  let B:=Matrix.vecMulVec k p
  have hBN:C*B≠0:=by rw [show B=Matrix.vecMulVec k p from rfl,Matrix.mul_vecMulVec];exact outer_row_vec_ne_zero _ _ hC hp0
  have hb(i:I):T.beta B i=dotProduct p ((T.V i).mulVec k):=beta_outer_column_eval T k p i
  have hOff(i:I)(hi:i∉R):(T.beta B i*T.gamma C i)•T.U i=0:=by
    by_cases hI:i∈G
    · by_cases hs:i∈S
      · rw [hCS i hs,mul_zero,zero_smul]
      · have hLM:i∈L∪M:=by by_contra hn;exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hI,hs⟩,hn⟩)
        rcases Finset.mem_union.mp hLM with hl|hm
        · obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp (hDirL i hl)
          rw [hb,←ht,dotProduct_smul,hpv,smul_zero,zero_mul,zero_smul]
        · obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp (hDirM i hm)
          rw [hb,←ht,dotProduct_smul,hpw,smul_zero,zero_mul,zero_smul]
    · rw [hb,hV i hI,dotProduct_zero,zero_mul,zero_smul]
  have hNative:=h.mul_cycleCB C B
  rw [←Finset.sum_subset (Finset.subset_univ R) (fun i _ hi=>hOff i hi)] at hNative
  have hR1:R.card=1:=by
    by_contra hn
    have hz:R=∅:=Finset.card_eq_zero.mp (by omega)
    rw [hz,Finset.sum_empty] at hNative
    exact hBN hNative.symm
  obtain ⟨j,hj⟩:=Finset.card_eq_one.mp hR1
  have hjG:j∈G:=by
    have hh:j∈R:=by rw [hj];simp
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hh).1).1
  rw [hj,Finset.sum_singleton] at hNative
  have hWeight:T.beta B j*T.gamma C j≠0:=fun he=>hBN (by rw [←hNative,he,zero_smul])
  have he:=congrArg (Matrix.vecMul k) hNative
  rw [Matrix.vecMul_smul,←Matrix.vecMul_vecMul,hRow,Matrix.zero_vecMul] at he
  exact hExt j hjG ((smul_eq_zero.mp he).resolve_left hWeight)

#print axioms fzero_seven_annihilator_has_special_test
#print axioms I5_seven_native_isolation_impossible
end M3Atoms
