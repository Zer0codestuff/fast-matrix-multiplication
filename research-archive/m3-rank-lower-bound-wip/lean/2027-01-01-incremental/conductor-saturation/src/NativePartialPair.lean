import PartialPairRankBudget
import SecondResponseGeometry
/-! Native realization of the partial-pair dimension budget. A single
word in the two-mask partial conductor is represented by its two test
matrices. Each physical row pair is in the actual second-response
compatibility kernel, and reciprocity constrains their sum. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor Module
variable {K I : Type*} [Field K] [Fintype I]

noncomputable def MatrixTape.BrentExact.secondRowMap
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta u:Fin 3→K) :
      (Fin 3→K)→ₗ[K](T.secondZ eta→ₗ[K](Fin 3→K)) where
  toFun r:={
    toFun z:=Matrix.vecMul r (h.secondRep eta u z).val
    map_add' z z':=by
      change Matrix.vecMul r ((h.secondRep eta u (z+z')).val)=_
      rw [map_add,Submodule.coe_add,Matrix.vecMul_add]
    map_smul' c z:=by
      change Matrix.vecMul r ((h.secondRep eta u (c•z)).val)=_
      rw [map_smul,Submodule.coe_smul,Matrix.vecMul_smul,RingHom.id_apply] }
  map_add' r s:=by ext z q;exact congrFun (Matrix.add_vecMul (h.secondRep eta u z).val r s) q
  map_smul' c r:=by ext z q;exact congrFun (Matrix.smul_vecMul c r (h.secondRep eta u z).val) q

theorem MatrixTape.BrentExact.secondRowMap_apply
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta u r:Fin 3→K) (z:T.secondZ eta) :
    h.secondRowMap eta u r z=Matrix.vecMul r (h.secondRep eta u z).val := rfl

noncomputable def MatrixTape.BrentExact.nativePairRep
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta u v:Fin 3→K) :
    (partialFirstCond T.testCode (T.maskLin eta u) (T.maskLin eta v))→ₗ[K]
        (Fin 3→ rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v)) := by
  let m:=T.maskLin eta u
  let n:=T.maskLin eta v
  let D:=partialFirstCond T.testCode m n
  let C0:=h.partialRepLin D m (fun d hd=>hd.1)
  let C1:=h.partialRepLin D n (fun d hd=>hd.2)
  let L:=rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v)
  have hrow (d:D) (p:Fin 3) : ((C0 d).row p,(C1 d).row p)∈L := by
    change h.secondRowMap eta v ((C0 d).row p)-h.secondRowMap eta u ((C1 d).row p)=0
    apply sub_eq_zero.mpr
    ext z q
    have he:=h.partial_pair_compatibility eta u v d.val z.val (C0 d) (C1 d)
      (h.secondRep eta u z).val (h.secondRep eta v z).val
      (fun i=>congrFun (h.partialRepLin_gamma D m (fun d hd=>hd.1) d) i)
      (fun i=>congrFun (h.partialRepLin_gamma D n (fun d hd=>hd.2) d) i)
      (fun i=>congrFun (h.beta_secondRep eta u z) i)
      (fun i=>congrFun (h.beta_secondRep eta v z) i)
    exact congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M p q) he
  exact {
    toFun d:=fun p=>⟨((C0 d).row p,(C1 d).row p),hrow d p⟩
    map_add' d e:=by
      funext p;apply Subtype.ext;apply Prod.ext
      · ext s;change C0 (d+e) p s=(C0 d+C0 e) p s;rw [map_add]
      · ext s;change C1 (d+e) p s=(C1 d+C1 e) p s;rw [map_add]
    map_smul' c d:=by
      funext p;apply Subtype.ext;apply Prod.ext
      · ext s;change C0 (c•d) p s=(c•C0 d) p s;rw [map_smul]
      · ext s;change C1 (c•d) p s=(c•C1 d) p s;rw [map_smul] }

theorem MatrixTape.BrentExact.nativePairRep_apply
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta u v:Fin 3→K)
    (d:partialFirstCond T.testCode (T.maskLin eta u) (T.maskLin eta v)) (p:Fin 3) :
    (h.nativePairRep eta u v d p).val=
      ((h.partialRepLin (partialFirstCond T.testCode (T.maskLin eta u) (T.maskLin eta v)) (T.maskLin eta u) (fun d hd=>hd.1) d).row p,(h.partialRepLin (partialFirstCond T.testCode (T.maskLin eta u) (T.maskLin eta v)) (T.maskLin eta v) (fun d hd=>hd.2) d).row p) := rfl

theorem MatrixTape.BrentExact.nativePairRep_injective
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta u v:Fin 3→K)
    (hm:∀ i,T.maskLin eta u i≠0) : Function.Injective (h.nativePairRep eta u v) := by
  intro d d' he
  apply h.partialRepLin_injective (partialFirstCond T.testCode (T.maskLin eta u) (T.maskLin eta v)) (T.maskLin eta u) (fun d hd=>hd.1) hm
  ext p s
  exact congrArg (fun f:(Fin 3→ rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v))=>
    (f p).val.1 s) he

theorem MatrixTape.BrentExact.nativePairRep_range_le
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta u v:Fin 3→K) (heta:eta≠0) :
    (h.nativePairRep eta u v).range≤(rowRecip (rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v)) u v).ker := by
  rintro f ⟨d,rfl⟩
  let D:=partialFirstCond T.testCode (T.maskLin eta u) (T.maskLin eta v)
  let C0:=h.partialRepLin D _ (fun d hd=>hd.1)
  let C1:=h.partialRepLin D _ (fun d hd=>hd.2)
  have hh:=h.partial_pair_reciprocity eta heta u v d.val (C0 d) (C1 d)
    (fun i=>congrFun (h.partialRepLin_gamma D (T.maskLin eta u) (fun d hd=>hd.1) d) i)
    (fun i=>congrFun (h.partialRepLin_gamma D (T.maskLin eta v) (fun d hd=>hd.2) d) i)
  apply LinearMap.mem_ker.mpr
  funext s
  change (∑ p,(v p*(C0 d p s)-u p*(C1 d p s)))=0
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun hh s)

theorem MatrixTape.BrentExact.native_partial_pair_budget
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (eta u v:Fin 3→K) (heta:eta≠0) (hm:∀ i,T.maskLin eta u i≠0) (hn:∀ i,T.maskLin eta v i≠0)
    (h0:∃ a:Fin 3→K,dotProduct v a=1∧dotProduct u a=0)
    (h1:∃ a:Fin 3→K,dotProduct v a=0∧dotProduct u a=1) :
    Module.finrank K ((h.secondRowMap eta u).range⊔(h.secondRowMap eta v).range :
      Submodule K (T.secondZ eta→ₗ[K](Fin 3→K)))≤4 ∧
    3≤Module.finrank K (h.nativePairRep eta u v).range := by
  have hD:=h.partialFirstCond_dim_ge_three hI eta heta _ _ ⟨u,rfl⟩ ⟨v,rfl⟩ hm hn
  have hr:=LinearMap.finrank_range_of_inj (h.nativePairRep_injective eta u v hm)
  have hR:=Submodule.finrank_mono (h.nativePairRep_range_le eta u v heta)
  have hd:3≤Module.finrank K (rowRecip (rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v)) u v).ker:=by omega
  exact ⟨partial_pair_image_sum_le_four _ _ u v h0 h1 hd,by omega⟩

#print axioms MatrixTape.BrentExact.secondRowMap
#print axioms MatrixTape.BrentExact.nativePairRep_injective
#print axioms MatrixTape.BrentExact.nativePairRep_range_le
#print axioms MatrixTape.BrentExact.native_partial_pair_budget
end M3Foundation
