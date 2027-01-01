import ResponseRelationCancellation
/-! A fixed physical annihilator row c defines a projection of the
surplus into a bank of rank-one binary dyads. Its rank is bounded by
the actual surplus code; zero inactive eta-kernel and native critical
relations force an explicit rank-one-free two-dimensional pencil. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Conductor M3Native
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
abbrev RowPair3 (K:Type*) := (Fin 3→K)×(Fin 3→K)

def pairBankEval (d:I→RowPair3 K) : RowPair3 K→ₗ[K](I→K) where
  toFun x i:=dotProduct x.1 (d i).1+dotProduct x.2 (d i).2
  map_add' x y:=by funext i;change dotProduct (x.1+y.1) (d i).1+dotProduct (x.2+y.2) (d i).2=_;simp [add_dotProduct];ring
  map_smul' c x:=by funext i;change dotProduct (c•x.1) (d i).1+dotProduct (c•x.2) (d i).2=c*(dotProduct x.1 (d i).1+dotProduct x.2 (d i).2);rw [smul_dotProduct,smul_dotProduct];ring

def pairBankSpan (d:I→RowPair3 K):Submodule K (RowPair3 K):=Submodule.span K (Set.range d)

theorem pairBankEval_ker (d:I→RowPair3 K) :
    (pairBankEval d).ker=(pairBankSpan d).dualAnnihilator.comap rowPairDot:=by
  ext x
  constructor
  · intro hx
    apply (Submodule.mem_dualAnnihilator _).mpr
    have hle:pairBankSpan d≤(rowPairDot x).ker:=Submodule.span_le.mpr (by
      rintro y ⟨i,rfl⟩
      exact congrFun (show pairBankEval d x=0 from hx) i)
    exact hle
  · intro hx
    apply LinearMap.mem_ker.mpr
    funext i
    exact (Submodule.mem_dualAnnihilator _).mp hx _ (Submodule.subset_span ⟨i,rfl⟩)

theorem pairBankEval_rank (d:I→RowPair3 K) :
    Module.finrank K (pairBankEval d).range=Module.finrank K (pairBankSpan d) := by
  let L:=pairBankSpan d
  let F:=pairBankEval d
  have he:F.ker.map rowPairDot=L.dualAnnihilator:=by
    change (pairBankEval d).ker.map rowPairDot=_
    rw [pairBankEval_ker]
    apply Submodule.map_comap_eq_self
    rw [LinearMap.range_eq_top.mpr rowPairDot_surjective];exact le_top
  have hk:Module.finrank K F.ker=Module.finrank K L.dualAnnihilator:=by
    rw [←he];exact (Submodule.equivMapOfInjective _ rowPairDot_injective F.ker).finrank_eq
  have hD:=Subspace.finrank_add_finrank_dualAnnihilator_eq L
  have hF:=LinearMap.finrank_range_add_finrank_ker F
  rw [hk] at hF
  change Module.finrank K F.range=Module.finrank K L
  omega

theorem pairBank_dual_mem (d:I→RowPair3 K) (y:RowPair3 K)
    (hy:∀ x,pairBankEval d x=0→dotProduct x.1 y.1+dotProduct x.2 y.2=0) :
    y∈pairBankSpan d := by
  by_contra hn
  obtain ⟨f,hf,hker⟩:=Submodule.exists_le_ker_of_notMem hn
  obtain ⟨x,hx⟩:=rowPairDot_surjective (K:=K) f
  have hX:pairBankEval d x=0:=by
    funext i
    have hh:=hker (show d i∈pairBankSpan d from Submodule.subset_span ⟨i,rfl⟩)
    change f (d i)=0 at hh
    rw [←hx] at hh
    exact hh
  have hh:=hy x hX
  change rowPairDot x y=0 at hh
  rw [hx] at hh
  exact hf hh

def projectedRowPair (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (z0 z1:T.secondZ eta) (c:Fin 3→K) (i:I):RowPair3 K:=
  (z0.val i•Matrix.vecMul c (T.W i),z1.val i•Matrix.vecMul c (T.W i))

def rowPairLift (L:Submodule K (RowPair3 K)) (c:Fin 3→K)
    (hc0:(c,0)∈L) (hc1:(0,c)∈L) (x:RowPair3 K) : Fin 3→L:=
  fun p=>x.1 p•(⟨(c,0),hc0⟩:L)+x.2 p•(⟨(0,c),hc1⟩:L)

theorem rowPairLift_eval (L:Submodule K (RowPair3 K)) (c:Fin 3→K)
    (hc0:(c,0)∈L) (hc1:(0,c)∈L) (x:RowPair3 K) (p:Fin 3) :
    (rowPairLift L c hc0 hc1 x p).val=(x.1 p•c,x.2 p•c):=by
  apply Prod.ext <;> simp [rowPairLift]

theorem MatrixTape.BrentExact.projectedRowPair_eval_surplus
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (z0 z1:T.secondZ eta) (c:Fin 3→K)
    (hc0:(c,0)∈responseAnnSpace (h.secondResponseSpace eta) z0 z1)
    (hc1:(0,c)∈responseAnnSpace (h.secondResponseSpace eta) z0 z1)
    (x:RowPair3 K) :
    h.responseSurplusMap eta z0 z1 (rowPairLift _ c hc0 hc1 x)=pairBankEval (projectedRowPair T eta z0 z1 c) x := by
  funext i
  rw [h.responseSurplusMap_formula]
  simp_rw [rowPairLift_eval,smul_dotProduct,smul_eq_mul]
  change (∑ p:Fin 3,(z0.val i*(x.1 p*dotProduct c (fun s=>T.W i s p))+
    z1.val i*(x.2 p*dotProduct c (fun s=>T.W i s p))))=
    dotProduct x.1 (z0.val i•Matrix.vecMul c (T.W i))+
    dotProduct x.2 (z1.val i•Matrix.vecMul c (T.W i))
  rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  change _=z0.val i*(∑ p:Fin 3,x.1 p*dotProduct c (fun s=>T.W i s p))+
    z1.val i*(∑ p:Fin 3,x.2 p*dotProduct c (fun s=>T.W i s p))
  simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]

theorem MatrixTape.BrentExact.projectedRowPair_dim_le_surplus
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (z0 z1:T.secondZ eta) (c:Fin 3→K)
    (hc0:(c,0)∈responseAnnSpace (h.secondResponseSpace eta) z0 z1)
    (hc1:(0,c)∈responseAnnSpace (h.secondResponseSpace eta) z0 z1) :
    Module.finrank K (pairBankSpan (projectedRowPair T eta z0 z1 c))≤
      Module.finrank K (h.responseSurplusMap eta z0 z1).range := by
  rw [←pairBankEval_rank]
  apply Submodule.finrank_mono
  rintro w ⟨x,rfl⟩
  exact ⟨rowPairLift _ c hc0 hc1 x,h.projectedRowPair_eval_surplus eta z0 z1 c hc0 hc1 x⟩

theorem relationRow_lift (L:Submodule K (RowPair3 K)) (u v c:Fin 3→K)
    (hc0:(c,0)∈L) (hc1:(0,c)∈L) (x:RowPair3 K) :
    responseRelationRow L u v (rowPairLift L c hc0 hc1 x)=
      (dotProduct v x.1-dotProduct u x.2)•c := by
  funext j
  change (∑ p:Fin 3,(v p*(rowPairLift L c hc0 hc1 x p).val.1 j-
    u p*(rowPairLift L c hc0 hc1 x p).val.2 j))=_
  simp_rw [rowPairLift_eval]
  simp only [Pi.smul_apply,smul_eq_mul,dotProduct]
  rw [sub_mul,Finset.sum_mul,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp;ring

theorem MatrixTape.BrentExact.projectedRowPair_contains_relation_outside
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (z0 z1:T.secondZ eta) (hZ:∀ z:T.secondZ eta,∃ a b:K,z=a•z0+b•z1)
    (u v c:Fin 3→K) (hc:c≠0)
    (hrel:T.maskLin eta u*z0.val+T.maskLin eta v*z1.val=0)
    (hc0:(c,0)∈responseAnnSpace (h.secondResponseSpace eta) z0 z1)
    (hc1:(0,c)∈responseAnnSpace (h.secondResponseSpace eta) z0 z1)
    (hcK:c∉etaLiteralRowKernel (activeV T (inactiveLabels T eta)) eta) :
    (v,-u)∈pairBankSpan (projectedRowPair T eta z0 z1 c) := by
  apply pairBank_dual_mem
  intro x hx
  have hzero:h.responseSurplusMap eta z0 z1 (rowPairLift _ c hc0 hc1 x)=0:=
    (h.projectedRowPair_eval_surplus eta z0 z1 c hc0 hc1 x).trans hx
  have he:=h.response_relation_cancel eta z0 z1 hZ u v hrel _ hzero
  rw [relationRow_lift] at he
  have he0:dotProduct v x.1-dotProduct u x.2=0:=by
    by_contra hn
    exact hcK ((Submodule.smul_mem_iff _ hn).mp he)
  change dotProduct x.1 v+dotProduct x.2 (-u)=0
  rw [dotProduct_neg,dotProduct_comm x.1 v,dotProduct_comm x.2 u]
  simpa [sub_eq_add_neg] using he0

theorem MatrixTape.BrentExact.projectedRowPair_contains_relation
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (z0 z1:T.secondZ eta) (hZ:∀ z:T.secondZ eta,∃ a b:K,z=a•z0+b•z1)
    (u v c:Fin 3→K) (hc:c≠0)
    (hrel:T.maskLin eta u*z0.val+T.maskLin eta v*z1.val=0)
    (hc0:(c,0)∈responseAnnSpace (h.secondResponseSpace eta) z0 z1)
    (hc1:(0,c)∈responseAnnSpace (h.secondResponseSpace eta) z0 z1)
    (hK:etaLiteralRowKernel (activeV T (inactiveLabels T eta)) eta=⊥) :
    (v,-u)∈pairBankSpan (projectedRowPair T eta z0 z1 c) := by
  apply h.projectedRowPair_contains_relation_outside eta z0 z1 hZ u v c hc hrel hc0 hc1
  rwa [hK,Submodule.mem_bot]

#print axioms pairBankEval_rank
#print axioms MatrixTape.BrentExact.projectedRowPair_dim_le_surplus
#print axioms MatrixTape.BrentExact.projectedRowPair_contains_relation
#print axioms MatrixTape.BrentExact.projectedRowPair_contains_relation_outside
end M3Foundation
