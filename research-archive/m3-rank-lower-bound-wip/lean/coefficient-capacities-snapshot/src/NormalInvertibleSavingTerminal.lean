import NormalThreeSavingClusters
import NormalOffpointGroupTerminal
import NormalRankOneSpace
import NormalSavingColumnCount
/-! Complete column-cluster counting in the invertible normal
row-evaluation case, followed by the separate native offpoint terminal. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K I J:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem normal_three_rows_span_normal
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hN:Module.finrank K N=3)
    (s:Fin 3→K) (hs:Function.Injective (normalRowEvaluation N s))
    (t r:Fin 3→Fin 3→K) (ht:∀ j,t j≠0) (hr:LinearIndependent K r)
    (hM:∀ j,Matrix.vecMulVec (t j) (r j)∈N):
    Submodule.span K (Set.range (fun j=>Matrix.vecMulVec (t j) (r j)))=N:=by
  let M:Fin 3→Matrix (Fin 3) (Fin 3) K:=fun j=>Matrix.vecMulVec (t j) (r j)
  have hwt(j:Fin 3):dotProduct s (t j)≠0:=normal_rankone_nonzero_weight N s hs _ _ (ht j) (hr.ne_zero j) (hM j)
  have hli:LinearIndependent K M:=by
    apply LinearIndependent.of_comp (rowApply s)
    have hh:=hr.units_smul (fun j=>Units.mk0 _ (hwt j))
    convert hh using 1
    funext j
    change Matrix.vecMul s (Matrix.vecMulVec (t j) (r j))=dotProduct s (t j) • r j
    rw [Matrix.vecMul_vecMulVec]
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hM j
  · rw [finrank_span_eq_card hli,Fintype.card_fin,hN]

set_option backward.isDefEq.respectTransparency false in
theorem normal_invertible_saving_terminal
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
    (F:StationarySavingFamily R N eta J):False:=by
  classical
  subst R
  subst T0
  let T0:=T.onFinset (Finset.univ\L)
  let R:=T0.rescaleU c
  have hI0:Fintype.card (residualLabels L)≤15:=by
    rw [Fintype.card_coe,Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ L),Finset.card_univ]
    omega
  have hFive:=F.at_least_five_savings hR hN hI0
  let S:=F.savingIndices
  let JS:=↥S
  have hJS:5≤Fintype.card JS:=by rw [Fintype.card_coe];exact hFive
  have hsave(j:JS):(F.G j.val).card=2:=(Finset.mem_filter.mp j.property).2
  let r:JS→Fin 3→K:=fun j=>F.r j.val
  have hr(j:JS):r j≠0:=F.r_nonzero j.val
  have hDistinct(i j:JS) (hne:i≠j):K∙r i≠K∙r j:=F.saving_distinct i.val j.val (fun he=>hne (Subtype.ext he)) (hsave i) (hsave j)
  have hnorm(j:JS):∃ t:Fin 3→K,t≠0∧N⊓stationaryRowBank (r j)=K∙(Matrix.vecMulVec t (r j))∧∀ k∈F.G j.val,R.V k∈N⊔stationaryRowBank (r j):=
    F.saving_normal j.val (hsave j)
  choose t ht hInter hV using hnorm
  have hM(j:JS):Matrix.vecMulVec (t j) (r j)∈N:=by
    have hh:Matrix.vecMulVec (t j) (r j)∈N⊓stationaryRowBank (r j):=by rw [hInter];exact Submodule.mem_span_singleton_self _
    exact hh.1
  let H:=Submodule.span K (Set.range r)
  have hH2:2≤Module.finrank K H:=by
    haveI:Nontrivial JS:=Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i,j,hij⟩:=exists_pair_ne JS
    have hli:=independent_of_distinct_lines (hr i) (hr j) (hDistinct i j hij)
    have hle:Submodule.span K (Set.range (![r i,r j]:Fin 2→Fin 3→K))≤H:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      fin_cases k
      · exact Submodule.subset_span ⟨i,rfl⟩
      · exact Submodule.subset_span ⟨j,rfl⟩
    have hh:=Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli,Fintype.card_fin] at hh
    exact hh
  have hH3:Module.finrank K H≤3:=by simpa using Submodule.finrank_le H
  by_cases hd2:Module.finrank K H=2
  · obtain ⟨u,hu,huLine⟩:=normal_two_span_common_column N s hs t r ht hr hM hDistinct (by omega) hd2
    have hCount:=stationary_saving_common_column_count h hI L c hc R rfl hR eta F u hu S (fun j hj=>by
      let k:JS:=⟨j,hj⟩
      refine ⟨hsave k,?_⟩
      rw [hInter k,outer_column_line_span_eq (t k) u (r k) hu (huLine k)])
    rw [Fintype.card_coe] at hJS
    omega
  have hd3:Module.finrank K H=3:=by omega
  obtain ⟨idx,hli,hspan⟩:=normal_saving_rows_basis r 3 hd3
  let tB:=t∘idx
  let rB:=r∘idx
  have htB(j:Fin 3):tB j≠0:=ht (idx j)
  have hNB(j:Fin 3):Matrix.vecMulVec (tB j) (rB j)∈N:=hM (idx j)
  have hNspan:=normal_three_rows_span_normal N hN s hs tB rB htB hli hNB
  have hRep(j:JS):∃ z:Fin 3→K,∑ i,z i • Matrix.vecMulVec (tB i) (rB i)=Matrix.vecMulVec (t j) (r j):=by
    apply normal_rankone_expand_of_row_span N s hs tB rB htB (fun i=>hr (idx i)) hNB (t j) (r j) (ht j) (hr j) (hM j)
    rw [hspan]
    exact Submodule.subset_span ⟨j,rfl⟩
  by_cases hPair:Pairwise (fun i j:Fin 3=>K∙tB i≠K∙tB j)
  · have hrow(j:JS):∃ i:Fin 3,K∙r j=K∙rB i:=by
      obtain ⟨z,hz⟩:=hRep j
      exact normal_distinct_basis_any_row (t j) (r j) (ht j) (hr j) tB rB htB hli hPair z hz
    choose k hk using hrow
    have hi:Function.Injective k:=by
      intro i j he
      by_contra hn
      exact hDistinct i j hn ((hk i).trans (by rw [he];exact (hk j).symm))
    have hh:=Fintype.card_le_of_injective k hi
    rw [Fintype.card_fin] at hh
    omega
  have hex:∃ i j:Fin 3,i≠j∧K∙tB i=K∙tB j:=by
    by_contra! hn
    exact hPair (fun i j hij=>hn i j hij)
  obtain ⟨i,j,hij,hijCol⟩:=hex
  obtain ⟨k,hik,hjk⟩:∃ k:Fin 3,i≠k∧j≠k:=by
    fin_cases i <;> fin_cases j <;> first | contradiction | exact ⟨0,by decide,by decide⟩ | exact ⟨1,by decide,by decide⟩ | exact ⟨2,by decide,by decide⟩
  have hAll(l:Fin 3):l=i∨l=j∨l=k:=by omega
  have hikCol:K∙tB i≠K∙tB k:=by
    intro he
    have hle:N≤normalColumnBank (tB i):=by
      rw [← hNspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨l,rfl⟩
      apply outer_mem_columnBank_of_line (tB i) (tB l) (rB l) (htB i)
      rcases hAll l with rfl|rfl|rfl
      · rfl
      · exact hijCol
      · exact he
    have heq:N=normalColumnBank (tB i):=Submodule.eq_of_le_of_finrank_le hle (by rw [hN,normalColumnBank_finrank _ (htB i),Fintype.card_fin])
    exact hrectCol _ (htB i) heq
  have hCluster(l:JS):
      (K∙t l=K∙tB i∧r l∈Submodule.span K ({rB i,rB j}:Set (Fin 3→K)))∨
      (K∙t l=K∙tB k∧K∙r l=K∙rB k):=by
    obtain ⟨z,hz⟩:=hRep l
    exact normal_three_basis_two_clusters (t l) (r l) (ht l) (hr l) tB rB htB hli i j k hij hik hjk hijCol hikCol z hz
  let A:Finset JS:=Finset.univ.filter (fun l=>K∙t l=K∙tB i)
  let B:=Finset.univ\A
  let E:JS↪J:=⟨Subtype.val,Subtype.val_injective⟩
  let A0:=A.map E
  have hA0:A0.card≤4:=by
    apply stationary_saving_common_column_count h hI L c hc R rfl hR eta F (tB i) (htB i) A0
    intro l hl
    obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hl
    have hline:K∙t q=K∙tB i:=(Finset.mem_filter.mp hq).2
    exact ⟨hsave q,(hInter q).trans (outer_column_line_span_eq (t q) (tB i) (r q) (htB i) hline)⟩
  have hAc:A.card≤4:=by simpa [A0] using hA0
  have hBrow(l:JS) (hl:l∈B):K∙r l=K∙rB k:=by
    rcases hCluster l with h0|h1
    · exact ((Finset.mem_sdiff.mp hl).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0.1⟩)).elim
    · exact h1.2
  have hBc:B.card≤1:=by
    apply Finset.card_le_one.mpr
    intro l hl m hm
    by_contra hn
    exact hDistinct l m hn ((hBrow l hl).trans (hBrow m hm).symm)
  have hAB:A.card+B.card=Fintype.card JS:=by
    rw [show B=Finset.univ\A from rfl,Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ A),Finset.card_univ]
    have hh:=Finset.card_le_univ A
    omega
  have hA4:A.card=4:=by omega
  have hJS5:Fintype.card JS=5:=by omega
  have hA0c:A0.card=4:=by simpa [A0] using hA4
  have hActive:13≤F.activeLabels.card:=by
    have hh:=F.savings_add_active
    rw [Fintype.card_coe] at hJS5
    change F.savingIndices.card=5 at hJS5
    omega
  let P:=Submodule.span K (Set.range (![rB i,rB j]:Fin 2→Fin 3→K))
  have hP:Module.finrank K P≤2:=by
    have hh:=finrank_range_le_card (R:=K) (![rB i,rB j]:Fin 2→Fin 3→K)
    change Module.finrank K P≤Fintype.card (Fin 2) at hh
    simpa using hh
  have hAnn:=laneAnnihilator_finrank P
  rw [Fintype.card_fin] at hAnn
  have hP0:laneAnnihilator P≠⊥:=by intro he;rw [he,finrank_bot] at hAnn;omega
  obtain ⟨y,hyP,hy0⟩:=(laneAnnihilator P).ne_bot_iff.mp hP0
  have hpy(v:Fin 3→K) (hv:v∈P):dotProduct v y=0:=by
    rw [dotProduct_comm]
    exact (Submodule.mem_dualAnnihilator (dotLin y)).mp hyP v hv
  have hri:rB i∈P:=Submodule.subset_span ⟨0,rfl⟩
  have hrj:rB j∈P:=Submodule.subset_span ⟨1,rfl⟩
  have hNy:∀ C∈N,C.mulVec y∈K∙tB k:=by
    have hle:N≤(K∙tB k).comap (rightApply (S:=Fin 3) y):=by
      rw [← hNspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨l,rfl⟩
      change (Matrix.vecMulVec (tB l) (rB l)).mulVec y∈K∙tB k
      rw [Matrix.vecMulVec_mulVec,op_smul_eq_smul]
      rcases hAll l with rfl|rfl|rfl
      · rw [hpy _ hri,zero_smul];exact Submodule.zero_mem _
      · rw [hpy _ hrj,zero_smul];exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    exact fun C hC=>hle hC
  have hRows(l:J) (hl:l∈A0):dotProduct (F.r l) y=0:=by
    obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hl
    have hline:K∙t q=K∙tB i:=(Finset.mem_filter.mp hq).2
    rcases hCluster q with h0|h1
    · apply hpy
      have hsP:Submodule.span K ({rB i,rB j}:Set (Fin 3→K))≤P:=by
        apply Submodule.span_le.mpr
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl|hv
        · exact hri
        · have hv':v=rB j:=Set.mem_singleton_iff.mp hv
          subst v;exact hrj
      exact hsP h0.2
    · exact (hikCol (hline.symm.trans h1.1)).elim
  exact normal_line_offpoint_group_terminal h hI L hL N hN hDel hrectCol hrectRow s hs eta u₀ c hc T0 rfl R rfl hR hi h1 hgen hEq F hActive A0 hA0c
    (fun l hl=>by obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hl;exact hsave q) y (tB k) hy0 (htB k) hNy hRows

#print axioms normal_invertible_saving_terminal
end M3Foundation
