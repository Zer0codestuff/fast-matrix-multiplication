import RegularI5CommonLeftNative
import RegularQ5RankTwo
/-! Full q5 common-left closure for five omitted labels.  Native
six-dimensional V aggregate and a dual isolated extra give the
strong point contradiction, including two proportional inactives. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem pureStationPlane_colBank (a k:Fin 3→K):pureStationPlane k a≤pointBank a:=by
  rintro _ ⟨r,hr,rfl⟩ q
  exact Submodule.mem_span_singleton.mpr ⟨r q,by funext p;simp [pureOuterRow,Matrix.vecMulVec_apply,mul_comm]⟩

theorem pureStationPlane_rowMass (a k:Fin 3→K) (ha:a≠0) (hk:k≠0):
    2≤Module.finrank K (rowAggregate (pureStationPlane k a)):=by
  obtain ⟨i,hi⟩:=M3Pointcap.exists_nonzero_coord ha
  have hle:(dotLin k).ker≤rowAggregate (pureStationPlane k a):=by
    intro r hr
    let C:=Matrix.vecMulVec a ((a i)⁻¹•r)
    have hC:C∈pureStationPlane k a:=⟨_,Submodule.smul_mem _ _ hr,rfl⟩
    have hh:(fun q=>C i q)∈rowAggregate (pureStationPlane k a):=
      Submodule.subset_span ⟨C.transpose,⟨C,hC,rfl⟩,i,rfl⟩
    have he:(fun q=>C i q)=r:=by
      funext q;change a i*((a i)⁻¹*r q)=r q
      rw [←mul_assoc,mul_inv_cancel₀ hi,one_mul]
    rwa [he] at hh
  have hd:=Submodule.finrank_mono hle
  rwa [dotLin_kernel_finrank_two k hk] at hd

theorem RegularResponseRows.q5_I5_projected_common_left_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact}
    {eta:Fin 3→K} {z:T.secondZ eta} {A B:Matrix (Fin 3) (Fin 3) K}
    (c:RegularResponseRows h eta z A B) (heta:eta≠0) (hi:Fintype.card I≤21) (G:Finset I) (hG:Gᶜ.card=5)
    (hB:Function.Injective (partialBetaLin T G)) (a s kMask k l:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0) (hl:l≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ) (hcap:EvalPointCapacity T eta)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB kMask wf).val=Matrix.vecMulVec k c.f)
    (hg:(PartialRep T eta G hB kMask wg).val=Matrix.vecMulVec k c.g)
    (hV:∀ i∉G,(T.V i).mulVec k=0) (hgen:FixedResponderMomentGeneric T eta a k)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hq:Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=5)
    (hIgen:InactiveColumnGeneric T.V eta) (hpair:BetaLiteralPairOnEta T eta) (hVnz:∀ i,T.V i≠0)
    (hcommon:∀ i:G,partialWordVector T eta G wf wg i≠0→(T.W i.val).mulVec a∈K∙l):False:=by
  classical
  have hnil (i:G) (hz:partialWordVector T eta G wf wg i=0): (T.V i.val).mulVec k=0:=by
    apply c.generic_project_zero_literal heta a k hgen i.val
    rw [←c.partial_special_projective_values G hB kMask k wf wg hf hg i,hz,smul_zero]
  have hgroup:∀ i,(T.V i).mulVec k=0∨(T.W i).mulVec a∈K∙l:=by
    intro i
    by_cases hi:i∈G
    · by_cases hz:partialWordVector T eta G wf wg ⟨i,hi⟩=0
      · exact Or.inl (hnil ⟨i,hi⟩ hz)
      · exact Or.inr (hcommon ⟨i,hi⟩ hz)
    · exact Or.inl (hV i hi)
  have hline:=native_responder_common_left_forces_special h a k l ha hk hl hgroup
  let Z:=G.filter fun i=>∀ hi:i∈G,partialWordVector T eta G wf wg ⟨i,hi⟩=0
  have hZG:Z⊆G:=Finset.filter_subset _ _
  have hz:∀ i:Z,partialWordVector T eta G wf wg ⟨i.val,hZG i.property⟩=0:=
    fun i=>(Finset.mem_filter.mp i.property).2 _
  obtain ⟨hZ,hprop⟩:=c.q5_inactive_capacity heta hi G hB wf wg hframe hq hIgen hpair hVnz Z hZG hz
  let E:=pureStationPlane k a
  have hE:supported T (Gᶜ∪Z) E:=by
    intro C hC i hi
    have hiG:i∈G:=by by_contra hn;exact hi (Finset.mem_union.mpr (Or.inl (Finset.mem_compl.mpr hn)))
    have hbi:partialWordVector T eta G wf wg ⟨i,hiG⟩≠0:=by
      intro hz'
      exact hi (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hiG,fun _=>hz'⟩)))
    have hh:=hcommon ⟨i,hiG⟩ hbi
    rw [hline] at hh
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hh
    obtain ⟨r,hr,rfl⟩:=hC
    change T.gamma (Matrix.vecMulVec a r) i=0
    change Matrix.trace (Matrix.vecMulVec a r*T.W i)=0
    rw [Matrix.trace_mul_comm]
    change tracePairLin (T.W i) (Matrix.vecMulVec a r)=0
    rw [tracePairLin_outer,←Matrix.dotProduct_mulVec,←ht,dotProduct_smul]
    have hr':dotProduct r k=0:=by rw [dotProduct_comm];exact hr
    rw [hr',smul_zero]
  let J0:=activeSlice T (Matrix.vecMulVec a s)
  have hCard:(Gᶜ\J0).card=2:=by rw [Finset.card_sdiff_of_subset hsub,hG,h3]
  obtain ⟨e,he⟩: (Gᶜ\J0).Nonempty:=Finset.card_pos.mp (by omega)
  have heG:e∉G:=Finset.mem_compl.mp (Finset.mem_sdiff.mp he).1
  have he0:e∉J0:=(Finset.mem_sdiff.mp he).2
  have hU:T.U e∉pointBank a:=by
    intro hU
    have hx: (T.U e).mulVec eta∈K∙a:=by
      rw [show (T.U e).mulVec eta=∑ q,eta q•(fun p=>T.U e p q) by funext p;simp [Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]]
      exact Submodule.sum_mem _ (fun j hj=>Submodule.smul_mem _ _ (hU j))
    have hh:=hcap a ha (insert e J0) (fun i hi=>by
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact hx
      · exact station_eval_point_membership h eta a s ha hs h3 i hi)
    rw [Finset.card_insert_of_notMem he0] at hh
    change J0.card=3 at h3
    omega
  apply hU
  exact native_E2_extra_isolated h E a (pureStationPlane_rowMass a k ha hk) (pureStationPlane_colBank a k)
    (Gᶜ∪Z) e (Finset.mem_union.mpr (Or.inl (Finset.mem_compl.mpr heG))) hE
    (q5_I5_literal_others_rank_five T G Z hG hZG e heG hZ hprop)

#print axioms RegularResponseRows.q5_I5_projected_common_left_impossible
end M3Atoms
