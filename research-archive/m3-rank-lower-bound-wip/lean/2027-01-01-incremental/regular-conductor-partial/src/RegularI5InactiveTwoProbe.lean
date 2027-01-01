import CapacityIntegration
import RegularI5SemiCommonImage
/-! Six-label capacity for literal factors annihilating one physical
axis and sending an independent axis into a single literal ray.
The coefficient subspace contains a full physical rowbank, so only
the already-proved weak fullpoint-four theorem is used. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem inactive_two_probe_capacity_six
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I≤21)
    (b k v:Fin 3→K) (hb:b≠0) (hk:k∉K∙b) (Z:Finset I)
    (hB:∀ i∈Z,(T.V i).mulVec b=0) (hV:∀ i∈Z,(T.V i).mulVec k∈K∙v):
    Z.card≤6:=by
  obtain ⟨q,hq,hAnn⟩:=two_annihilator_ray b k hb hk
  obtain ⟨r0,r,hr00,hr01,hr0,hr1⟩:=dual_probes_of_nonprop b k hb hk
  let E:=rowOnlyBank (K∙q)⊔K∙Matrix.vecMulVec v r
  have hE:Module.finrank K E≤4:=by
    have hh:=Submodule.finrank_sup_add_finrank_inf_eq (rowOnlyBank (P:=Fin 3) (K∙q)) (K∙Matrix.vecMulVec v r)
    rw [rowOnlyBank_finrank,finrank_span_singleton hq,Fintype.card_fin,mul_one] at hh
    have hd:Module.finrank K (K∙Matrix.vecMulVec v r)≤1:=(finrank_span_le_card _).trans (by simp)
    change Module.finrank K E+_=_ at hh
    omega
  apply exact_weak_fullrow_four h hi q hq E le_sup_left hE Z
  intro i hiZ
  let V:=T.V i
  have hMem:V-Matrix.vecMulVec (V.mulVec k) r∈rowOnlyBank (K∙q):=by
    intro p
    apply hAnn
    · change dotProduct b (fun j=>(V-Matrix.vecMulVec (V.mulVec k) r) p j)=0
      rw [dotProduct_comm]
      have hB':(V-Matrix.vecMulVec (V.mulVec k) r).mulVec b=0:=by
        rw [Matrix.sub_mulVec,hB i hiZ,Matrix.vecMulVec_mulVec,hr0,op_smul_eq_smul,zero_smul,sub_zero]
      exact congrFun hB' p
    · change dotProduct k (fun j=>(V-Matrix.vecMulVec (V.mulVec k) r) p j)=0
      rw [dotProduct_comm]
      have hK':(V-Matrix.vecMulVec (V.mulVec k) r).mulVec k=0:=by
        rw [Matrix.sub_mulVec,Matrix.vecMulVec_mulVec,hr1,op_smul_eq_smul,one_smul,sub_self]
      exact congrFun hK' p
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hV i hiZ)
  have hRight:Matrix.vecMulVec (V.mulVec k) r∈K∙Matrix.vecMulVec v r:=by
    change Matrix.vecMulVec ((T.V i).mulVec k) r∈_
    rw [←hc,Matrix.smul_vecMulVec]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  exact Submodule.mem_sup.mpr ⟨_,hMem,_,hRight,sub_add_cancel _ _⟩

#print axioms inactive_two_probe_capacity_six
end M3Atoms
