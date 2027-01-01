import BR09FastSourcePolyPack


/- SOURCE R09FastSourceTensor.lean -/
namespace M3Graph.R09Loc.Fast
open M3MixedLaurent
variable {K:Type*} [Field K]

abbrev FastTensor:=Fin 6→Fin 6→Fin 6→FastPoly
def fastApplyOp (f:FastTensor) (op:RowOp):FastTensor:=
  fun a b c=>if op.mode=0 then
    if a=op.dest then mergeAdd (f a b c) (mergeMul (sortedPack op.weight) (f op.src b c)) else f a b c
  else if op.mode=1 then
    if b=op.dest then mergeAdd (f a b c) (mergeMul (sortedPack op.weight) (f a op.src c)) else f a b c
  else if c=op.dest then mergeAdd (f a b c) (mergeMul (sortedPack op.weight) (f a b op.src)) else f a b c
def fastApplyOps (f:FastTensor) (L:List RowOp):FastTensor:=L.foldl fastApplyOp f
def fastRotate (f:FastTensor) (t:Fin 3):FastTensor:=
  if t=0 then f else if t=1 then (fun a b c=>f c a b) else fun a b c=>f b c a

def fastCaseTensor (s:CaseSpec) (base:PTensor):FastTensor:=
  let f:FastTensor:=fun a b c=>fastSubstitute (caseVar s) (base a b c)
  fastRotate (if s.op then fastApplyOps f (canonicalOps s.a s.b) else f) s.rot
def fastCaseProjected (s:CaseSpec) (base:PTensor) (a:Fin 5) (b c:Fin 6):FastPoly:=
  let f:=fastCaseTensor s base
  let p:=f (droppedKeep s.drop a) b c
  if s.w[a.val]?.getD false then mergeAdd p (f s.drop b c) else p

theorem fastApplyOp_eval (x:Fin 6→K) (f:FastTensor) (g:PTensor) (op:RowOp)
    (h:∀a b c,fastEval x (f a b c)=evalP x (g a b c)) (a b c:Fin 6):
    fastEval x (fastApplyOp f op a b c)=evalP x (applyOp g op a b c):=by
  unfold fastApplyOp applyOp
  split_ifs <;>simp [mergeAdd_eval,mergeMul_eval,h]
theorem fastApplyOps_eval (x:Fin 6→K) (L:List RowOp) (f:FastTensor) (g:PTensor)
    (h:∀a b c,fastEval x (f a b c)=evalP x (g a b c)) (a b c:Fin 6):
    fastEval x (fastApplyOps f L a b c)=evalP x (applyOps g L a b c):=by
  induction L generalizing f g with
  | nil=>exact h a b c
  | cons op L ih=>exact ih _ _ (fastApplyOp_eval x f g op h)
theorem fastRotate_eval (x:Fin 6→K) (f:FastTensor) (g:PTensor) (t:Fin 3)
    (h:∀a b c,fastEval x (f a b c)=evalP x (g a b c)) (a b c:Fin 6):
    fastEval x (fastRotate f t a b c)=evalP x (rotatedTensor g t a b c):=by
  unfold fastRotate rotatedTensor
  split_ifs <;>exact h _ _ _
theorem fastCaseTensor_eval (x:Fin 6→K) (s:CaseSpec) (base:PTensor) (a b c:Fin 6):
    fastEval x (fastCaseTensor s base a b c)=evalP x (caseTensor s base a b c):=by
  unfold fastCaseTensor caseTensor
  apply fastRotate_eval
  cases hs:s.op
  · simp [hs,fastSubstitute_eval]
  · simp only [hs,if_true]
    intro i j k
    exact fastApplyOps_eval x _ _ _ (fun a b c=>fastSubstitute_eval x _ _) i j k
theorem fastCaseProjected_eval (x:Fin 6→K) (s:CaseSpec) (base:PTensor)
    (a:Fin 5) (b c:Fin 6):
    fastEval x (fastCaseProjected s base a b c)=evalP x (caseProjected s base a b c):=by
  unfold fastCaseProjected caseProjected
  split_ifs <;>simp [mergeAdd_eval,fastCaseTensor_eval]

end M3Graph.R09Loc.Fast
#print axioms M3Graph.R09Loc.Fast.fastCaseProjected_eval
