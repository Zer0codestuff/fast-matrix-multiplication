import BinaryQuarticRelation
import SecondBlockBasis
/-! Native t=3 (or t=2) first-conductor-zero partial row-pair argument:
if two row images span rank four, their two-dimensional compatibility
pencil forces a quadratic relation on W evaluated at the annihilator of
the two input vectors. This contradicts the generic no-quadrics locus. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem MatrixTape.gamma_outer_dot (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (a r:RowVector K) (i:I) : T.gamma (Matrix.vecMulVec a r) i=dotProduct r ((T.W i).mulVec a) := by
  change (∑ p:Fin 3,∑ s:Fin 3,(a p*r s)*T.W i s p)=_
  rw [Finset.sum_comm]
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro p hp
  ring

theorem pairAlongColumn_mem_recip_of_ann
    (L:Submodule K (RowVector K×RowVector K)) (w:L) (u v a:RowVector K)
    (hu:dotProduct u a=0) (hv:dotProduct v a=0) :
    pairAlongColumn L w a∈(rowRecip L u v).ker := by
  apply LinearMap.mem_ker.mpr
  funext s
  change (∑ p,(v p*(a p*w.val.1 s)-u p*(a p*w.val.2 s)))=0
  simp_rw [←mul_assoc]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.sum_mul]
  change dotProduct v a*w.val.1 s-dotProduct u a*w.val.2 s=0
  rw [hu,hv,zero_mul,zero_mul,sub_zero]

theorem MatrixTape.BrentExact.pencil_row_annihilates_W_eval
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta u v a:RowVector K)
    (hEq:(h.nativePairRep eta u v).range=(rowRecip (rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v)) u v).ker)
    (hu:dotProduct u a=0) (hv:dotProduct v a=0)
    (hm:∀ i,T.maskLin eta u i≠0) (w:rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v)) (i:I) :
    dotProduct (w.val.2-(T.maskLin eta v i/T.maskLin eta u i)•w.val.1) ((T.W i).mulVec a)=0 := by
  let L:=rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v)
  have hw:=pairAlongColumn_mem_recip_of_ann L w u v a hu hv
  rw [←hEq] at hw
  obtain ⟨d,hd⟩:=hw
  let D:=partialFirstCond T.testCode (T.maskLin eta u) (T.maskLin eta v)
  let C0:=h.partialRepLin D _ (fun d hd=>hd.1)
  let C1:=h.partialRepLin D _ (fun d hd=>hd.2)
  have he0:C0 d=Matrix.vecMulVec a w.val.1:=by
    ext p s
    exact congrArg (fun f:Fin 3→L=>(f p).val.1 s) hd
  have he1:C1 d=Matrix.vecMulVec a w.val.2:=by
    ext p s
    exact congrArg (fun f:Fin 3→L=>(f p).val.2 s) hd
  have hh0:=congrFun (h.partialRepLin_gamma D (T.maskLin eta u) (fun d hd=>hd.1) d) i
  have hh1:=congrFun (h.partialRepLin_gamma D (T.maskLin eta v) (fun d hd=>hd.2) d) i
  change T.gamma (C0 d) i=T.maskLin eta u i*d.val i at hh0
  change T.gamma (C1 d) i=T.maskLin eta v i*d.val i at hh1
  rw [he0,T.gamma_outer_dot] at hh0
  rw [he1,T.gamma_outer_dot] at hh1
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,hh0,hh1]
  field_simp [hm i]
  <;> ring

theorem MatrixTape.BrentExact.native_partial_no_four_d0
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (eta u v a:RowVector K) (heta:eta≠0)
    (hm:∀ i,T.maskLin eta u i≠0) (hn:∀ i,T.maskLin eta v i≠0)
    (h0:∃ x:RowVector K,dotProduct v x=1∧dotProduct u x=0)
    (h1:∃ x:RowVector K,dotProduct v x=0∧dotProduct u x=1)
    (hg:MaskRatioGeneric (T.maskSpace eta) (T.maskLin eta u) (T.maskLin eta v))
    (hD:T.conductorD eta=⊥) (hu:dotProduct u a=0) (hv:dotProduct v a=0)
    (hno:∀ c:Fin 6→K,(∀ i,∑ j,quadraticMonomials ((T.W i).mulVec a) j*c j=0)→c=0) :
    Module.finrank K ((h.secondRowMap eta u).range⊔(h.secondRowMap eta v).range :
      Submodule K (T.secondZ eta→ₗ[K]RowVector K))≤3 := by
  classical
  let A0:=h.secondRowMap eta u
  let A1:=h.secondRowMap eta v
  let L:=rowPairKernel A0 A1
  let E:=(h.nativePairRep eta u v).range
  obtain ⟨hp,hE⟩:=h.native_partial_pair_budget hI eta u v heta hm hn h0 h1
  change Module.finrank K (A0.range⊔A1.range : Submodule K _)≤4 at hp
  change 3≤Module.finrank K E at hE
  by_contra! hbad
  change 3<Module.finrank K (A0.range⊔A1.range : Submodule K _) at hbad
  have hd:=rowPair_kernel_rank A0 A1
  change Module.finrank K (A0.range⊔A1.range : Submodule K _)+Module.finrank K L=6 at hd
  have hL:Module.finrank K L=2:=by omega
  have hER:=h.nativePairRep_range_le eta u v heta
  change E≤(rowRecip L u v).ker at hER
  have hP:PairNoProportional L E:=nativePairRep_no_proportional_of_first_zero h eta u v hm hg hD
  have hfree:=rowPair_rankone_free_of_large_code L u v hL E hE hP hER h0 h1
  have hS:=rowPair_rankone_free_aggregate_three L hL hfree
  have hR:=rowRecip_kernel_rank L u v h0 h1
  change Module.finrank K (rowRecip L u v).ker+Module.finrank K (rowPairAggregate L)=3*Module.finrank K L at hR
  rw [hL,hS] at hR
  have hRR:Module.finrank K (rowRecip L u v).ker≤Module.finrank K E:=by omega
  have hEq:E=(rowRecip L u v).ker:=Submodule.eq_of_le_of_finrank_le hER hRR
  let e:=Module.finBasisOfFinrankEq K L hL
  have hLI:LinearIndependent K (![e 0,e 1]:Fin 2→L) := by
    convert e.linearIndependent using 1
    funext j;fin_cases j <;> rfl
  let t:I→K:=fun i=>T.maskLin eta v i/T.maskLin eta u i
  have hLi(i:I):LinearIndependent K (![ (e 0).val.2-t i•(e 0).val.1,(e 1).val.2-t i•(e 1).val.1]:Fin 2→RowVector K) := by
    simpa only [one_smul] using rowPair_ratio_eval_independent L hfree (e 0) (e 1) hLI 1 (t i) one_ne_zero
  obtain ⟨c,hc,hrel⟩:=cross_pencils_force_quadratic (e 0).val (e 1).val t (fun i=>(T.W i).mulVec a) hLi
    (fun i=>h.pencil_row_annihilates_W_eval eta u v a hEq hu hv hm (e 0) i)
    (fun i=>h.pencil_row_annihilates_W_eval eta u v a hEq hu hv hm (e 1) i)
  exact hc (hno c hrel)

#print axioms MatrixTape.BrentExact.native_partial_no_four_d0
end M3Foundation
