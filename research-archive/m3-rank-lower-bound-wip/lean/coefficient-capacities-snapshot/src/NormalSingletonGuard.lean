import NormalCompletion
/-! A rank-one residual first coefficient must annihilate the physical
normal on its row: arbitrary rank-one completion plus strong pointcap3. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Native M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K] [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

noncomputable def singletonNormalComplement (N : Matrix Q S K) (hN:N≠0)
    (a : S→K) (s : Q→K) (hdual:tracePairLin (Matrix.vecMulVec a s) N=1) :
    NormalComplement (J:=Unit) (K∙N) := by
  classical
  let v : ↥(K∙N) := ⟨N,Submodule.subset_span (by simp)⟩
  have hv : v≠0 := by intro he; exact hN (congrArg Subtype.val he)
  let b:=FiniteDimensional.basisSingleton Unit (finrank_span_singleton hN) v hv
  refine ⟨b,fun _=>a,fun _=>s,?_⟩
  intro j k
  cases j; cases k
  change tracePairLin (Matrix.vecMulVec a s) (b ()).val=1
  rw [show b ()=v from FiniteDimensional.basisSingleton_apply _ _ _ _ _]
  exact hdual

theorem singletonNormalComplement_s (N:Matrix Q S K) (hN:N≠0)
    (a:S→K) (s:Q→K) (hdual:tracePairLin (Matrix.vecMulVec a s) N=1) :
    (singletonNormalComplement N hN a s hdual).s ()=s := by
  classical
  rfl

theorem MatrixTape.completeNormal_U_inr_literal [DecidableEq P] {N : Submodule K (Matrix Q S K)}
    (T : MatrixTape K P Q S I) (D : NormalComplement (J:=Unit) N) (p:P) :
    (T.completeNormal D).U (Sum.inr ((),p))=Matrix.vecMulVec (Pi.single p (1:K)) (D.s ()) := by
  classical
  ext q j
  simp [MatrixTape.completeNormal,Matrix.vecMulVec_apply,Pi.single_apply]

theorem normal_singleton_rankone_row_guard
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N : Matrix (Fin 3) (Fin 3) K) (hN:N≠0)
    (h : T.RestrictedExact (normalTests (K∙N))) (hcard:Fintype.card I≤18)
    (i:I) (a r : Fin 3→K) (hr:r≠0) (hU:T.U i=Matrix.vecMulVec a r) :
    Matrix.vecMul r N=0 := by
  classical
  by_contra hn
  obtain ⟨s,hs⟩:=exists_nonzero_coord hn
  let x : Fin 3→K:=Pi.single s ((Matrix.vecMul r N) s)⁻¹
  have hdual : tracePairLin (Matrix.vecMulVec x r) N=1 := by
    change traceLinearMap (Matrix.vecMulVec x r) N=1
    have he : traceLinearMap (Matrix.vecMulVec x r) N=traceLinearMap N (Matrix.vecMulVec x r) := by
      change Matrix.trace (Matrix.vecMulVec x r*N)=Matrix.trace (N*Matrix.vecMulVec x r)
      exact Matrix.trace_mul_comm _ _
    rw [he,trace_outer_normal,Matrix.dotProduct_mulVec]
    change dotProduct (Matrix.vecMul r N) (Pi.single s ((Matrix.vecMul r N) s)⁻¹)=1
    rw [dotProduct_single,mul_inv_cancel₀ hs]
  let D := singletonNormalComplement N hN x r hdual
  let R := T.completeNormal D
  have hR : R.BrentExact := h.completeNormal D
  have hR21 : Fintype.card (Sum I (Unit×Fin 3))≤21 := by simp; omega
  let emb : Fin 3↪Sum I (Unit×Fin 3) := ⟨fun p=>Sum.inr ((),p),fun _ _ he=>congrArg Prod.snd (Sum.inr.inj he)⟩
  let G := insert (Sum.inl i) (Finset.univ.map emb)
  have hG4 : G.card=4 := by
    have hnot : Sum.inl i∉Finset.univ.map emb := by
      rintro h
      obtain ⟨p,hp,he⟩:=Finset.mem_map.mp h
      cases he
    rw [Finset.card_insert_of_notMem hnot,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  have hpoint : colPoint R.reverse.rotate.rotate r G := by
    intro j hj q
    rcases Finset.mem_insert.mp hj with rfl|hj
    · refine ⟨a q,fun p=>?_⟩
      change T.U i q p=a q*r p
      rw [hU]
      rfl
    · obtain ⟨p,hp,rfl⟩:=Finset.mem_map.mp hj
      refine ⟨(Pi.single (M:=fun _ : Fin 3=>K) p (1:K)) q,fun p'=>?_⟩
      change R.U (Sum.inr ((),p)) q p' = _
      rw [show R.U (Sum.inr ((),p))=Matrix.vecMulVec (Pi.single p (1:K)) (D.s ()) from
        T.completeNormal_U_inr_literal D p]
      rw [show D.s ()=r from singletonNormalComplement_s N hN x r hdual]
      rfl
  have hh:=strong_point3 hR.reverse.rotate.rotate hR21 r hr G hpoint
  omega

#print axioms normal_singleton_rankone_row_guard
end M3Foundation
