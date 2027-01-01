import CriticalProjectedPlaneCount
/-! Count support after projecting a nonzero physical row. The null
projection lives in a literal physical plane of capacity eight,
while each surviving critical node has capacity three. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Native M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [DecidableEq K]
namespace CriticalSecondData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta:Fin 3→K}

theorem projectedRankOne_impossible (S:CriticalSecondData T eta) (h:T.BrentExact)
    (hI:Fintype.card I=21) (c:Fin 3→K) (hc:c≠0) (hcap:EvalPointCapacity T eta)
    (hact:14≤S.active.card)
    (hd:Module.finrank K (pairBankSpan (projectedRowPair T eta S.z0 S.z1 c))≤1) : False := by
  classical
  let d:=projectedRowPair T eta S.z0 S.z1 c
  let G:=S.projectedActive c
  let D:=pairBankSpan d
  change Module.finrank K D≤1 at hd
  have hlow:=S.projectedActive_lower_bound h hI c hc
  change S.active.card≤G.card+8 at hlow
  have hG:G.Nonempty:=Finset.card_pos.mp (by omega)
  obtain ⟨i0,hi0⟩:=hG
  let w:=d i0
  have hw2:w.2≠0:=S.projected_pair_nonzero c i0 hi0
  have hw:w≠0:=fun he=>hw2 (congrArg Prod.snd he)
  have he:K∙w=D:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨i0,rfl⟩)) (by rwa [finrank_span_singleton hw])
  have ht (i:I) (hi:i∈G):S.t i=S.t i0:=by
    let x:=d i
    have hx:x∈K∙w:=by rw [he];exact Submodule.subset_span ⟨i,rfl⟩
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hx
    have hwshape:w.1+S.t i0•w.2=0:=S.projected_pair_shape c i0 (Finset.mem_filter.mp (Finset.mem_filter.mp hi0).1).2
    have hxshape:x.1+S.t i•x.2=0:=S.projected_pair_shape c i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have hx2:x.2≠0:=S.projected_pair_nonzero c i hi
    have ha0:a≠0:=by
      intro he
      rw [he,zero_smul] at ha
      exact hx2 (congrArg Prod.snd ha.symm)
    have hh:w.1+S.t i•w.2=0:=by
      rw [←ha] at hxshape
      change a•w.1+S.t i•(a•w.2)=0 at hxshape
      rw [smul_smul,mul_comm (S.t i) a,←smul_smul,←smul_add] at hxshape
      exact (smul_eq_zero.mp hxshape).resolve_left ha0
    have he:(S.t i-S.t i0)•w.2=0:=by
      rw [sub_smul]
      exact sub_eq_zero.mpr ((add_left_cancel (hh.trans hwshape.symm)))
    exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hw2)
  have hG3:G.card≤3:=S.node_group_capacity hcap G (S.t i0)
    (fun i hi=>⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2,ht i hi⟩)
  omega

#print axioms projectedRankOne_impossible
end CriticalSecondData
end M3Foundation
