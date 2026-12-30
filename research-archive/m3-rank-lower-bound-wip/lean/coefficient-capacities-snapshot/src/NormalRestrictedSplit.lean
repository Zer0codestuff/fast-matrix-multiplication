import NormalTripleConductorCount
import MMRank.LinearRankSum
/-! Native rank-eighteen split of the first factor against the full
projected second coefficient and third coefficient. The split is a
linear injection of three copies of the restricted six-dimensional
physical second-test bank, not a full native rank assertion. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [Fintype I]

abbrev RestrictedSplitInput (N:Submodule K (Matrix (Fin 3) (Fin 3) K)):=Fin 3→normalTests N
abbrev RestrictedSplitOutput (K:Type*):=Fin 3→Matrix (Fin 3) (Fin 3) K

def restrictedSplitNative (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) :
    RestrictedSplitInput N→ₗ[K]RestrictedSplitOutput K where
  toFun X q s p:=(X p).val s q
  map_add' X Y:=rfl
  map_smul' c X:=rfl

theorem restrictedSplitNative_injective (N:Submodule K (Matrix (Fin 3) (Fin 3) K)):
    Function.Injective (restrictedSplitNative N) := by
  intro x y he
  funext p
  apply Subtype.ext
  ext s q
  exact congrFun (congrFun (congrFun he q) s) p

def restrictedSplitEval (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (i:I) :
    RestrictedSplitInput N→ₗ[K](Fin 3→K) where
  toFun X p:=T.beta (X p).val i
  map_add' X Y:=by
    funext p
    exact congrFun (T.betaLin.map_add (X p).val (Y p).val) i
  map_smul' c X:=by
    funext p
    exact congrFun (T.betaLin.map_smul c (X p).val) i

def restrictedSplitOuter (W:Matrix (Fin 3) (Fin 3) K) :
    (Fin 3→K)→ₗ[K]RestrictedSplitOutput K where
  toFun x q:=x q • W
  map_add' x y:=by funext q; exact add_smul _ _ _
  map_smul' c x:=by funext q; simp [smul_smul]

def restrictedSplitTerm (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (i:I) :
    RestrictedSplitInput N→ₗ[K]RestrictedSplitOutput K :=
  (restrictedSplitOuter (T.W i)).comp ((T.U i).transpose.mulVecLin.comp (restrictedSplitEval T N i))

theorem restrictedSplitTerm_rank (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (i:I) :
    Module.finrank K (restrictedSplitTerm T N i).range≤(T.U i).rank := by
  let A:=(T.U i).transpose.mulVecLin
  let B:=A.comp (restrictedSplitEval T N i)
  have hB:B.range≤A.range:=by rintro _ ⟨x,rfl⟩; exact ⟨restrictedSplitEval T N i x,rfl⟩
  have h1:Module.finrank K B.range≤Module.finrank K A.range:=Submodule.finrank_mono hB
  have h2:Module.finrank K (restrictedSplitTerm T N i).range≤Module.finrank K B.range:=by
    change Module.finrank K ((restrictedSplitOuter (T.W i)).comp B).range≤_
    rw [LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  have hA:Module.finrank K A.range=(T.U i).rank:=by
    change Module.finrank K (Matrix.mulVecLin (T.U i).transpose).range=_
    rw [Matrix.finrank_range_mulVecLin,Matrix.rank_transpose]
  omega

theorem MatrixTape.RestrictedExact.restrictedSplit_sum_eq
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (h:T.RestrictedExact (normalTests N)) :
    (∑ i,restrictedSplitTerm T N i)=restrictedSplitNative N:=by
  classical
  apply LinearMap.ext
  intro X
  funext q s p
  simp only [LinearMap.sum_apply,Finset.sum_apply,Matrix.sum_apply]
  change (∑ i,((restrictedSplitOuter (T.W i)) (((T.U i).transpose).mulVec (restrictedSplitEval T N i X))) q s p)=(X p).val s q
  simp only [restrictedSplitOuter,LinearMap.coe_mk,AddHom.coe_mk,Matrix.smul_apply,smul_eq_mul,
    Matrix.mulVec,Matrix.transpose_apply,dotProduct,restrictedSplitEval,Finset.sum_mul]
  rw [Finset.sum_comm]
  have hs (p':Fin 3): (∑ i,T.U i p' q*T.beta (X p').val i*T.W i s p)=
      if p'=p then (X p').val s q else 0:=by
    have hh:=congrFun (congrFun (h.1 (Matrix.single q p' 1) (X p').val (X p').property) s) p
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at hh
    have ha(i:I):T.alpha (Matrix.single q p' 1) i=T.U i p' q:=by
      rw [show Matrix.single q p' (1:K)=Matrix.vecMulVec (Pi.single q 1) (Pi.single p' 1) from by
        ext a b; by_cases ha:q=a <;> by_cases hb:p'=b <;> simp [Matrix.single,Matrix.vecMulVec_apply,Pi.single_apply,ha,hb]]
      simp [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate,Matrix.vecMulVec_apply,Pi.single_apply,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
    simp_rw [ha] at hh
    rw [hh]
    by_cases he:p'=p
    · subst p'; simp
    · simp [he,Ne.symm he]
  simp_rw [hs]
  rw [Finset.sum_eq_single p]
  · simp
  · intro j hj hne; simp [hne]
  · simp

theorem MatrixTape.RestrictedExact.restrictedSplit_rank_bound
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (h:T.RestrictedExact (normalTests N)) :
    3*Module.finrank K (normalTests N)≤∑ i,(T.U i).rank:=by
  have hs:=MMRank.finrank_range_sum_le (fun i=>restrictedSplitTerm T N i)
  rw [h.restrictedSplit_sum_eq,← (LinearEquiv.ofInjective _ (restrictedSplitNative_injective N)).finrank_eq] at hs
  simp only [RestrictedSplitInput,Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hs
  exact hs.trans (Finset.sum_le_sum (fun i _=>restrictedSplitTerm_rank T N i))

#print axioms restrictedSplitNative_injective
#print axioms MatrixTape.RestrictedExact.restrictedSplit_rank_bound
end M3Foundation
