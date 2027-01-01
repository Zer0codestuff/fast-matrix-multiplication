import BR09ResidualKoszulPack
import BR09CaseDataCorePack
import BR09PolyCorePack


/- SOURCE R09CaseRankTransport.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent M3Native
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
theorem rankNine_applyOp (x:Fin 6→K) (f:PTensor) (op:RowOp)
    (h:RankNine (evalTensor x f)):RankNine (evalTensor x (applyOp f op)):=by
  obtain ⟨U,V,W,h⟩:=h
  by_cases h0:op.mode=0
  · refine ⟨fun i a=>if a=op.dest then U i a+evalP x op.weight*U i op.src else U i a,V,W,?_⟩
    intro a b c
    by_cases ha:a=op.dest
    · simp only [evalTensor] at h
      simp only [evalTensor,applyOp,h0,if_true,ha,evalP_plus,evalP_times,h,add_mul,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring
    · simpa [evalTensor,applyOp,h0,ha] using h a b c
  · by_cases h1:op.mode=1
    · refine ⟨U,fun i b=>if b=op.dest then V i b+evalP x op.weight*V i op.src else V i b,W,?_⟩
      intro a b c
      by_cases hb:b=op.dest
      · simp only [evalTensor] at h
        simp only [evalTensor,applyOp,h0,h1,show (1:Fin 3)≠0 by decide,if_false,if_true,hb,evalP_plus,evalP_times,h,mul_add,add_mul,Finset.sum_add_distrib,Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        ring
      · simpa [evalTensor,applyOp,h0,h1,hb] using h a b c
    · refine ⟨U,V,fun i c=>if c=op.dest then W i c+evalP x op.weight*W i op.src else W i c,?_⟩
      intro a b c
      by_cases hc:c=op.dest
      · simp only [evalTensor] at h
        simp only [evalTensor,applyOp,h0,h1,if_false,if_true,hc,evalP_plus,evalP_times,h,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        ring
      · simpa [evalTensor,applyOp,h0,h1,hc] using h a b c

theorem rankNine_applyOps (x:Fin 6→K) (f:PTensor) (L:List RowOp)
    (h:RankNine (evalTensor x f)):RankNine (evalTensor x (applyOps f L)):=by
  induction L generalizing f with
  | nil=>exact h
  | cons op L ih=>exact ih _ (rankNine_applyOp x f op h)

theorem rankNine_rotate (x:Fin 6→K) (f:PTensor) (rot:Fin 3)
    (h:RankNine (evalTensor x f)):RankNine (evalTensor x (rotatedTensor f rot)):=by
  obtain ⟨U,V,W,h⟩:=h
  fin_cases rot
  · exact ⟨U,V,W,by simpa [rotatedTensor,evalTensor] using h⟩
  · refine ⟨V,W,U,?_⟩
    intro a b c
    simpa [rotatedTensor,evalTensor,mul_comm,mul_left_comm,mul_assoc] using h c a b
  · refine ⟨W,U,V,?_⟩
    intro a b c
    simpa [rotatedTensor,evalTensor,mul_comm,mul_left_comm,mul_assoc] using h b c a

def caseSubstitution (x:Fin 6→K) (s:CaseSpec):Fin 6→K:=fun i=>evalP x (caseVar s i)

theorem caseTensor_hasNine (x:Fin 6→K) (s:CaseSpec) (base:PTensor)
    (h:RankNine (evalTensor (caseSubstitution x s) base)):RankNine (evalTensor x (caseTensor s base)):=by
  let f:PTensor:=fun a b c=>substitute (caseVar s) (base a b c)
  have he:evalTensor x f=evalTensor (caseSubstitution x s) base:=by
    funext a b c
    exact substitute_eval x _ _
  have hf:RankNine (evalTensor x f):=he.symm ▸ h
  unfold caseTensor
  apply rankNine_rotate
  cases hs:s.op
  · simpa [hs,f] using hf
  · simpa [hs,f] using rankNine_applyOps x f (canonicalOps s.a s.b) hf

def fieldProjected (C:CaseData) (x:Fin 6→K):Fin 5→Matrix (Fin 6) (Fin 6) K:=
  fun a c b=>evalP x (storedProject C.projected a b c)

theorem caseProjection_rank_le54 (C:CaseData) (x:Fin 6→K) (base:PTensor)
    (hp:∀a b c,projectedCell C.spec base C.projected a b c=true)
    (h:RankNine (evalTensor (caseSubstitution x C.spec) base)):
    (residualKoszul (fieldProjected C x)).rank≤54:=by
  obtain ⟨U,V,W,hT⟩:=caseTensor_hasNine x C.spec base h
  change ∀a b c,evalP x (caseTensor C.spec base a b c)=∑i,U i a*V i b*W i c at hT
  let U':Fin 9→Fin 5→K:=fun i a=>
    U i (droppedKeep C.spec.drop a)+if C.spec.w[a.val]?.getD false then U i C.spec.drop else 0
  have hp' (a:Fin 5) (b c:Fin 6):fieldProjected C x a c b=
      evalP x (caseProjected C.spec base a b c):=eqCheck_correct _ _ (hp a b c)
  have hn:∀a c b,fieldProjected C x a c b=∑i,U' i a*V i b*W i c:=by
    intro a c b
    rw [hp']
    unfold caseProjected U'
    cases hw:C.spec.w[a.val]?.getD false
    · simp [hw,hT]
    · simp [hw,hT,add_mul,Finset.sum_add_distrib]
  simpa using residualKoszul_rank_bound (I:=Fin 9) _ U' V W hn

theorem caseMatrix_eval (C:CaseData) (x:Fin 6→K):
    evalMat (nilBase (K:=K)) x (caseMatrix C.spec C.projected)=
      (residualKoszul (fieldProjected C x)).submatrix (rowIndex C.spec) (colIndex C.spec):=by
  ext i j
  change evalP x (caseMatrix C.spec C.projected i j)=residualKoszul (fieldProjected C x) (rowIndex C.spec i) (colIndex C.spec j)
  unfold caseMatrix residualKoszul fieldProjected
  simp only [Matrix.submatrix_apply,evalP_plus,evalP_minus]
  split_ifs <;>simp

end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.caseProjection_rank_le54
#print axioms M3Graph.R09Loc.caseMatrix_eval
