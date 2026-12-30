import NormalOffpointResponse
import NormalOffpointNative
import NormalSavingFamilyCount
/-! Four line savings consume eight original labels. The remaining
stationary physical tests project to at most two columns; a full-rank
inactive U label exists by the rank-eighteen split. The offpoint
response forces its V test to vanish as well, leaving at most six. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap M3PlaneFilter
variable {K I J:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

set_option backward.isDefEq.respectTransparency false in
theorem normal_line_offpoint_group_terminal
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (L:Finset I) (hL:6≤L.card) (N:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hN:Module.finrank K N=3) (hDel:∀ i∈L,T.V i∈N)
    (hrectCol:∀ a:Fin 3→K,a≠0→N≠normalColumnBank a)
    (hrectRow:∀ r:Fin 3→K,r≠0→N≠rowOnlyBank (P:=Fin 3) (K∙r))
    (s:Fin 3→K) (hs:Function.Injective (normalRowEvaluation N s))
    (eta u₀:Fin 3→K) (c:residualLabels L→K) (hc:∀ i,c i≠0)
    (T0:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (residualLabels L)) (hT0def:T0=T.onFinset (Finset.univ\L))
    (R:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (residualLabels L)) (hRdef:R=T0.rescaleU c)
    (hR:R.RestrictedExact (normalTests N)) (hi:Function.Injective R.gammaLin)
    (h1:∀ i,R.maskLin eta u₀ i=1) (hgen:MMRank.MatrixDirectionGeneric T0.U eta)
    (hEq:R.conductorD eta=R.conductorE eta)
    (F:StationarySavingFamily R N eta J) (hA:13≤F.activeLabels.card)
    (S:Finset J) (hS:S.card=4) (hSaving:∀ j∈S,(F.G j).card=2)
    (y u:Fin 3→K) (hy:y≠0) (hu:u≠0) (hNy:∀ C∈N,C.mulVec y∈K∙u)
    (hRows:∀ j∈S,dotProduct (F.r j) y=0):False:=by
  classical
  subst R
  subst T0
  let T0:=T.onFinset (Finset.univ\L)
  let R:=T0.rescaleU c
  have hT0:T0.RestrictedExact (normalTests N):=h.restrict_delete_V N (Finset.univ\L) (fun i hi=>hDel i (by simpa using hi))
  have hI0:Fintype.card (residualLabels L)≤15:=by
    rw [Fintype.card_coe,Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ L),Finset.card_univ]
    omega
  have hU0:∀ i,T0.U i≠0:=by
    have hm:=h.isMinimal_of_card_eq21 (by have hh:=h.length_ge_twenty_one;omega)
    intro i hz
    apply hm.no_zero_product i.val
    intro p q q' s s' p'
    change T0.U i p q*T.V i.val q' s*T.W i.val s' p'=0
    rw [hz];simp
  let E:=R.physicalE eta
  let C:=fun j:J=>Matrix.vecMulVec (F.a j) (F.r j)
  let A:=E.map (rightApply (S:=Fin 3) y)
  have hA2:Module.finrank K A≤2:=by
    let B:=Finset.univ\S
    have hB:B.card=2:=by rw [show B=Finset.univ\S from rfl,Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ S),Finset.card_univ,F.six,hS]
    let C':↥B→Fin 3→K:=fun j=>(C j.val).mulVec y
    have hle:A≤Submodule.span K (Set.range C'):=by
      change (R.physicalE eta).map (rightApply (S:=Fin 3) y)≤_
      rw [F.physical_span,Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
      by_cases hj:j∈S
      · have hz:(C j).mulVec y=0:=by
          change (Matrix.vecMulVec (F.a j) (F.r j)).mulVec y=0
          rw [Matrix.vecMulVec_mulVec,op_smul_eq_smul,hRows j hj,zero_smul]
        change (C j).mulVec y∈Submodule.span K (Set.range C')
        rw [hz]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩⟩,rfl⟩
    have hh:=finrank_range_le_card (R:=K) C'
    rw [Fintype.card_coe,hB] at hh
    change Module.finrank K (Submodule.span K (Set.range C'))≤2 at hh
    exact (Submodule.finrank_mono hle).trans hh
  have hOff:=normal_full_U_offpoint_eval hT0 hN hrectCol hrectRow hI0 hU0 s hs eta u₀ c hc h1 hgen hi hEq y u hy hu hNy hA2
  let Gline:=S.biUnion F.G
  have hLineCard:Gline.card=8:=by
    unfold Gline
    rw [Finset.card_biUnion (fun i hi j hj hne=>F.disjoint hne)]
    rw [Finset.sum_congr rfl hSaving]
    simp [hS]
  have hVline(i:residualLabels L) (hi:i∈Gline):(T0.V i).mulVec y∈K∙u:=by
    obtain ⟨j,hj,hij⟩:=Finset.mem_biUnion.mp hi
    obtain ⟨t,ht,hn,hv⟩:=F.saving_normal j (hSaving j hj)
    have hmem:=hv i hij
    obtain ⟨B,hB,C',hC',he⟩:=Submodule.mem_sup.mp hmem
    have hCY:C'.mulVec y=0:=by
      obtain ⟨a,ha⟩:=matrix_in_rowbank_is_outer (F.r j) (F.r_nonzero j) C' hC'
      rw [ha,Matrix.vecMulVec_mulVec,op_smul_eq_smul,hRows j hj,zero_smul]
    change (T0.V i).mulVec y∈K∙u
    have he':B+C'=T0.V i:=he
    rw [← he',Matrix.add_mulVec,hCY,add_zero]
    exact hNy B hB
  have hFull:∃ i:residualLabels L,(R.U i).rank=3:=by
    by_contra! hnone
    let A':=F.activeLabels
    have hsum1:(∑ i∈A',(R.U i).rank)≤A'.card:=by
      have hh:=(Finset.sum_le_sum (s:=A') (fun i hi=>show (R.U i).rank≤1 from by
        obtain ⟨j,hj,hij⟩:=Finset.mem_biUnion.mp hi
        exact F.low j i hij))
      simpa only [Finset.sum_const,smul_eq_mul,mul_one] using hh
    have hsum2:(∑ i∈Finset.univ\A',(R.U i).rank)≤(Fintype.card (residualLabels L)-A'.card)*2:=by
      have hb (i:residualLabels L):(R.U i).rank≤2:=by
        have hu:=Matrix.rank_le_card_width (R.U i)
        rw [Fintype.card_fin] at hu
        have hn:=hnone i
        omega
      have hh:=Finset.sum_le_sum (s:=Finset.univ\A') (fun i _=>hb i)
      rw [Finset.sum_const,smul_eq_mul,Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ A'),Finset.card_univ] at hh
      exact hh
    have hDisj:Disjoint A' (Finset.univ\A'):=by
      apply Finset.disjoint_left.mpr;intro i hi hj;exact (Finset.mem_sdiff.mp hj).2 hi
    have hUnion:A'∪(Finset.univ\A')=Finset.univ:=Finset.union_sdiff_of_subset (Finset.subset_univ A')
    have hsum:(∑ i,(R.U i).rank)=(∑ i∈A',(R.U i).rank)+(∑ i∈Finset.univ\A',(R.U i).rank):=by
      calc
        _=∑ i∈A'∪(Finset.univ\A'),(R.U i).rank:=by rw [hUnion]
        _=_:=Finset.sum_union hDisj
    have hN6:Module.finrank K (normalTests N)=6:=by
      have hh:=normalTests_finrank N
      rw [hN,Fintype.card_fin] at hh
      omega
    have hRank:=hR.restrictedSplit_rank_bound
    rw [hN6,hsum] at hRank
    have hA':A'.card≤Fintype.card (residualLabels L):=Finset.card_le_univ A'
    change 13≤A'.card at hA
    omega
  obtain ⟨i0,hi0⟩:=hFull
  have hi0orig:(T0.U i0).rank=3:=by
    change ((c i0)⁻¹ • T0.U i0).rank=3 at hi0
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero (hc i0)))] at hi0
    exact hi0
  have hVi0: (T0.V i0).mulVec y∈K∙u:=hOff i0 hi0orig
  have hi0line:i0∉Gline:=by
    intro hm
    obtain ⟨j,hj,hi⟩:=Finset.mem_biUnion.mp hm
    have hh:=F.low j i0 hi
    change (R.U i0).rank≤1 at hh
    have he:=hi0orig
    have hrank: (R.U i0).rank=(T0.U i0).rank:=Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero (hc i0)))
    rw [hrank,he] at hh
    omega
  let J0:=L∪(insert i0 Gline).map (residualEmbed L)
  have hJ0:J0.card≥15:=by
    rw [show J0=L∪(insert i0 Gline).map (residualEmbed L) from rfl,
      Finset.card_union_of_disjoint (residual_map_disjoint L (insert i0 Gline)),Finset.card_map,
      Finset.card_insert_of_notMem hi0line,hLineCard]
    omega
  let Gbad:=Finset.univ\J0
  have hGbad:Gbad.card≤6:=by
    rw [show Gbad=Finset.univ\J0 from rfl,Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ J0),Finset.card_univ]
    omega
  apply normal_offpoint_native_impossible h hI y u hy hu Gbad hGbad
  intro i hi
  have hj:i∈J0:=by simpa [Gbad] using hi
  rcases Finset.mem_union.mp hj with hj|hj
  · exact hNy _ (hDel i hj)
  · change i∈(insert i0 Gline).map (residualEmbed L) at hj
    obtain ⟨j,hj',heq⟩:=Finset.mem_map.mp hj
    rw [← heq]
    rcases Finset.mem_insert.mp hj' with rfl|hj'
    · exact hVi0
    · exact hVline j hj'

#print axioms normal_line_offpoint_group_terminal
end M3Foundation
