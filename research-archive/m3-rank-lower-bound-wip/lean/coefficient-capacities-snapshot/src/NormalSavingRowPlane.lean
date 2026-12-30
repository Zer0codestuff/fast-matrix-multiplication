import NormalStationarySaving
/-! Native rank-two saving groups are saturated in the physical first
row plane annihilating the unique rank-one normal column. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem normal_saving_row_response
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (t r:Fin 3→K)
    (ht:t≠0) (hr:r≠0) (hNR:N⊓stationaryRowBank r=K∙(Matrix.vecMulVec t r)) :
    (normalTests N).map (rowApply r)=(dotLin t).ker := by
  classical
  apply le_antisymm
  · rintro q ⟨B,hB,rfl⟩
    apply LinearMap.mem_ker.mpr
    have htN:Matrix.vecMulVec t r∈N:=by
      have hh:Matrix.vecMulVec t r∈N⊓stationaryRowBank r:=by rw [hNR]; exact Submodule.mem_span_singleton_self _
      exact hh.1
    have hz:traceLinearMap B (Matrix.vecMulVec t r)=0:=(mem_normalTests N B).mp hB _ htN
    rw [trace_outer_normal,Matrix.dotProduct_mulVec] at hz
    change dotProduct t (Matrix.vecMul r B)=0
    rwa [dotProduct_comm]
  · intro q hq
    by_contra hn
    obtain ⟨f,hf,hann⟩:=Submodule.exists_le_ker_of_notMem hn
    obtain ⟨v,hv⟩:=dotLin_surjective f
    have hVN:Matrix.vecMulVec v r∈N:=by
      apply normalTests_detect N
      intro B hB
      have hR:(rowApply r) B∈(normalTests N).map (rowApply r):=⟨B,hB,rfl⟩
      have hz:=LinearMap.mem_ker.mp (hann hR)
      rw [← hv] at hz
      rw [trace_outer_normal,Matrix.dotProduct_mulVec,dotProduct_comm]
      exact hz
    have hVR:Matrix.vecMulVec v r∈stationaryRowBank r:=by
      intro p
      change v p • r∈K∙r
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hm:Matrix.vecMulVec v r∈N⊓stationaryRowBank r:=⟨hVN,hVR⟩
    rw [hNR] at hm
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
    obtain ⟨j,hj⟩:=exists_nonzero_coord hr
    have he:v=c • t:=by
      funext i
      have hh:=congrFun (congrFun hc i) j
      change c*(t i*r j)=v i*r j at hh
      change v i=c*t i
      apply mul_right_cancel₀ hj
      rw [mul_assoc]
      exact hh.symm
    apply hf
    rw [← hv,he]
    change dotProduct (c • t) q=0
    have hh:=LinearMap.mem_ker.mp hq
    change dotProduct t q=0 at hh
    rw [smul_dotProduct,hh,smul_zero]

theorem normal_saving_U_in_plane
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N)) (t r a:Fin 3→K)
    (ht:t≠0) (hr:r≠0) (ha:a≠0)
    (hNR:N⊓stationaryRowBank r=K∙(Matrix.vecMulVec t r))
    (G:Finset I) (hG:G.card≤2) (hSup:∀ i∉G,T.gamma (Matrix.vecMulVec a r) i=0) :
    ∀ i∈G,T.U i∈rowOnlyBank (P:=Fin 3) (dotLin t).ker := by
  classical
  let R:Submodule K (Fin 3→K):=(dotLin t).ker
  let L:=R.map (outerColumnLin (P:=Fin 3) a)
  let U:=activeU T G
  have hL:L≤U:=by
    rintro C ⟨q,hq,rfl⟩
    have hR:=normal_saving_row_response N t r ht hr hNR
    change q∈(dotLin t).ker at hq
    rw [← hR] at hq
    obtain ⟨B,hB,hq⟩:=hq
    have hh:=h.2 (Matrix.vecMulVec a r) B hB
    rw [Matrix.vecMulVec_mul] at hh
    change Matrix.vecMulVec a q∈U
    change Matrix.vecMul r B=q at hq
    rw [← hq,← hh]
    have hs:(∑ i:I,(T.gamma (Matrix.vecMulVec a r) i*T.beta B i) • T.U i)=
      ∑ i∈G,(T.gamma (Matrix.vecMulVec a r) i*T.beta B i) • T.U i:=by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi hnot
      simp [hSup i hnot]
    rw [hs]
    apply U.sum_mem
    intro i hi
    exact U.smul_mem _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
  have hInject:Function.Injective (outerColumnLin (P:=Fin 3) a):=by
    obtain ⟨p,hp⟩:=exists_nonzero_coord ha
    intro x y he
    funext j
    have hh:=congrFun (congrFun he p) j
    exact mul_left_cancel₀ hp hh
  have hdim:Module.finrank K L=2:=by
    rw [← normal_perp_dim_two t ht]
    exact (Submodule.equivMapOfInjective _ hInject R).finrank_eq.symm
  have hU:Module.finrank K U≤G.card:=by
    have hh:=finrank_range_le_card (R:=K) (fun i:↥G=>T.U i.val)
    change Module.finrank K U≤Fintype.card ↥G at hh
    simpa using hh
  have hEq:L=U:=Submodule.eq_of_le_of_finrank_le hL (by omega)
  intro i hi
  have hmem:T.U i∈U:=Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  rw [← hEq] at hmem
  obtain ⟨q,hq,he⟩:=hmem
  rw [← he]
  intro p
  exact R.smul_mem _ hq

#print axioms normal_saving_row_response
#print axioms normal_saving_U_in_plane
end M3Foundation
