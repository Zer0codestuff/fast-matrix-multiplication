import NormalStationarySavingFamily
import NormalRestrictedSplit
/-! Native stationary group counting: at least three savings, and at
least five in the invertible row-evaluation case by the independent
rank-eighteen split of the first factor. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap M3PlaneFilter
variable {K I J:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

noncomputable def StationarySavingFamily.activeLabels
    {R:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} {eta:Fin 3→K}
    (F:StationarySavingFamily R N eta J):Finset I:=Finset.univ.biUnion F.G

noncomputable def StationarySavingFamily.savingIndices
    {R:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} {eta:Fin 3→K}
    (F:StationarySavingFamily R N eta J):Finset J:=Finset.univ.filter (fun j=>(F.G j).card=2)

theorem StationarySavingFamily.active_card_sum
    {R:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} {eta:Fin 3→K}
    (F:StationarySavingFamily R N eta J):F.activeLabels.card=∑ j,(F.G j).card:=by
  unfold StationarySavingFamily.activeLabels
  rw [Finset.card_biUnion (fun i hi j hj hne=>F.disjoint hne)]

theorem StationarySavingFamily.savings_add_active
    {R:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} {eta:Fin 3→K}
    (F:StationarySavingFamily R N eta J):F.activeLabels.card+F.savingIndices.card=18:=by
  have hlocal(j:J):3=(F.G j).card+(if (F.G j).card=2 then 1 else 0):=by
    have hb:=F.card_bounds j
    split_ifs <;> omega
  have he:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _=>hlocal j)
  rw [Finset.sum_add_distrib] at he
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,F.six] at he
  rw [← Finset.sum_filter] at he
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at he
  rw [F.active_card_sum]
  exact he.symm

theorem StationarySavingFamily.at_least_three_savings
    {R:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} {eta:Fin 3→K}
    (F:StationarySavingFamily R N eta J) (hI:Fintype.card I≤15):3≤F.savingIndices.card:=by
  have hh:=F.savings_add_active
  have ha:=Finset.card_le_univ F.activeLabels
  omega

theorem StationarySavingFamily.at_least_five_savings
    {R:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} {eta:Fin 3→K}
    (F:StationarySavingFamily R N eta J) (h:R.RestrictedExact (normalTests N))
    (hN:Module.finrank K N=3) (hI:Fintype.card I≤15):5≤F.savingIndices.card:=by
  classical
  let A:=F.activeLabels
  have hA(i:I) (hi:i∈A):(R.U i).rank≤1:=by
    obtain ⟨j,hj,hij⟩:=Finset.mem_biUnion.mp hi
    exact F.low j i hij
  have hB(i:I):(R.U i).rank≤3:=by
    have hh:=Matrix.rank_le_card_width (R.U i)
    simpa using hh
  have h1:(∑ i∈A,(R.U i).rank)≤A.card:=by
    simpa using (Finset.sum_le_sum (s:=A) fun i hi=>hA i hi)
  have h2:(∑ i∈Finset.univ\A,(R.U i).rank)≤(Fintype.card I-A.card)*3:=by
    have hh:=Finset.sum_le_sum (s:=Finset.univ\A) (fun i hi=>hB i)
    simpa [Finset.card_sdiff] using hh
  have hUnion:A∪(Finset.univ\A)=Finset.univ:=by simp
  have hDisj:Disjoint A (Finset.univ\A):=by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hj).2 hi
  have hSum:∑ i,(R.U i).rank=(∑ i∈A,(R.U i).rank)+(∑ i∈Finset.univ\A,(R.U i).rank):=by
    calc
      _=∑ i∈A∪(Finset.univ\A),(R.U i).rank:=by rw [hUnion]
      _=_:=Finset.sum_union hDisj
  have hDim:Module.finrank K (normalTests N)=6:=by
    have hh:=normalTests_finrank N
    rw [hN,Fintype.card_fin] at hh
    omega
  have hRank:=h.restrictedSplit_rank_bound
  rw [hDim,hSum] at hRank
  have hAcard:A.card≤Fintype.card I:=Finset.card_le_univ A
  have hh:=F.savings_add_active
  change A.card+_=18 at hh
  omega

theorem StationarySavingFamily.no_saving_impossible
    {R:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} {eta:Fin 3→K}
    (F:StationarySavingFamily R N eta J) (hI:Fintype.card I≤15)
    (hn:∀ t r:Fin 3→K,t≠0→ r≠0→N⊓stationaryRowBank r≠K∙(Matrix.vecMulVec t r)):False:=by
  have hh:=F.at_least_three_savings hI
  obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega : 0<F.savingIndices.card)
  have hj2:(F.G j).card=2:=(Finset.mem_filter.mp hj).2
  obtain ⟨t,ht,he,_⟩:=F.saving_normal j hj2
  exact hn t (F.r j) ht (F.r_nonzero j) he

theorem StationarySavingFamily.rowplane_impossible
    {R:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} {eta:Fin 3→K}
    (F:StationarySavingFamily R N eta J) (hI:Fintype.card I≤15)
    (S:Submodule K (Fin 3→K)) (hNS:N≤rowOnlyBank (P:=Fin 3) S)
    (hcap:∀ G:Finset I,(∀ i∈G,R.V i∈rowOnlyBank (P:=Fin 3) S)→G.card≤2):False:=by
  classical
  let G:=F.savingIndices.biUnion F.G
  have hGcard:G.card=2*F.savingIndices.card:=by
    unfold G
    rw [Finset.card_biUnion (fun i hi j hj hne=>F.disjoint hne)]
    have he:∀ j∈F.savingIndices,(F.G j).card=2:=fun j hj=>(Finset.mem_filter.mp hj).2
    rw [Finset.sum_congr rfl he]
    simp [mul_comm]
  have hBank(i:I) (hi:i∈G):R.V i∈rowOnlyBank (P:=Fin 3) S:=by
    obtain ⟨j,hj,hiG⟩:=Finset.mem_biUnion.mp hi
    have hj2:(F.G j).card=2:=(Finset.mem_filter.mp hj).2
    obtain ⟨t,ht,he,hV⟩:=F.saving_normal j hj2
    have htN:Matrix.vecMulVec t (F.r j)∈N:=by
      have hh:Matrix.vecMulVec t (F.r j)∈N⊓stationaryRowBank (F.r j):=by rw [he];exact Submodule.mem_span_singleton_self _
      exact hh.1
    obtain ⟨p,hp⟩:=exists_nonzero_coord ht
    have hh:t p • F.r j∈S:=(hNS htN) p
    have hr:=S.smul_mem (t p)⁻¹ hh
    rw [smul_smul,inv_mul_cancel₀ hp,one_smul] at hr
    have hR:stationaryRowBank (F.r j)≤rowOnlyBank (P:=Fin 3) S:=by
      intro C hC q
      obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp (hC q)
      rw [← ha]
      exact S.smul_mem _ hr
    exact (sup_le hNS hR) (hV i hiG)
  have h2:=hcap G hBank
  have h3:=F.at_least_three_savings hI
  omega

#print axioms StationarySavingFamily.at_least_five_savings
#print axioms StationarySavingFamily.no_saving_impossible
#print axioms StationarySavingFamily.rowplane_impossible
end M3Foundation
