import FullPointSixCapacity
import PlaneSmallRank730
/-! In an exact-five plane, five-dimensional weighted exterior
stationarity is impossible already by the literal group counts:
all groups have at most 5n/2 labels, but the thirteen nonold labels
would require 26≤25. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Integration M3SharpPlane
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem rank_three_beta_group_cap730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (r:Fin 3→K) (hr:r≠0) (G L:Finset (Fin 21)) (h3:L.card=3) (hd:Disjoint G L)
    (hrow:∀i∈L,T.V i∈rowOnlyBank (K∙r))
    (hrank:Module.finrank K (exteriorBeta T r G).range=3):G.card≤7:=by
  let E:=rowOnlyBank (K∙r)⊔activeV T G
  have he:=exterior_beta_rank_rowbank T r hr G
  rw [hrank,Fintype.card_fin] at he
  have hdim:Module.finrank K E≤6:=he.le
  have hmem:∀j∈G∪L,T.V j∈E:=by
    intro j hj
    rcases Finset.mem_union.mp hj with hh|hh
    · exact (show activeV T G≤E from le_sup_right) (Submodule.subset_span ⟨⟨j,hh⟩,rfl⟩)
    · exact (show rowOnlyBank (K∙r)≤E from le_sup_left) (hrow j hh)
  have hcap:=exact_fullrow_six_capacity T h (by simp) r hr E le_sup_left hdim (G∪L) hmem
  rw [Finset.card_union_of_disjoint hd,h3] at hcap
  omega

theorem exact_five_stationarity_impossible730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (a r:Fin 3→K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (I₀:Finset (Fin 21)) (h5:I₀.card=5)
    (hplane:∀i∈I₀,wRow T r i=0)
    (hn:∀i∈Finset.univ\I₀,wRow T r i≠0)
    (hrank:Module.finrank K (exteriorBeta T r (Finset.univ\I₀)).range=5)
    (x y:Fin 3→K)
    (hprobes:let J:=Finset.univ\I₀
      let u:{i // i∈J}→K:=fun j=>T.gamma (Matrix.vecMulVec x r) j
      let v:{i // i∈J}→K:=fun j=>T.gamma (Matrix.vecMulVec y r) j
      (∀i,u i≠0)∧(∀i,v i≠0)∧
      (∀i j,v i/u i=v j/u j→wRow T r i∈K∙wRow T r j)∧probeCode T r J x=probeCode T r J y):False:=by
  classical
  let J:=Finset.univ\I₀
  let L:=activeSlice T (Matrix.vecMulVec a r)
  let u:{i // i∈J}→K:=fun j=>T.gamma (Matrix.vecMulVec x r) j
  let v:{i // i∈J}→K:=fun j=>T.gamma (Matrix.vecMulVec y r) j
  let t:=fun j=>v j/u j
  let D:Submodule K ({i // i∈J}→K):=(exteriorBeta T r J).range
  obtain ⟨hu,hv,hsep,he⟩:=hprobes
  have he':D.map (diagLin u)=D.map (diagLin v):=by
    rw [←weightMap_eq_diagLin,←weightMap_eq_diagLin];exact he
  have hDc:∀l z,z∈D→fibreLin t l z∈D:=
    diag_code_fibre_closed D (D.map (diagLin u)) u v hu rfl he'.symm
  have hL:L⊆J:=by
    intro i hi
    by_contra hn
    have hh:T.gamma (Matrix.vecMulVec a r) i≠0:=by simpa [L,activeSlice] using hi
    have hi0:i∈I₀:=by by_contra he;exact hn (by simp [J,he])
    exact hh (by rw [gamma_outer_wRow,hplane i hi0,zero_dotProduct])
  have hrow:∀i∈L,T.V i∈rowOnlyBank (K∙r):=
    fun i hi=>rankOne_support3_transpose_bank h a r ha hr (by simp) h3 i hi
  obtain ⟨fresh,hfresh⟩:=exists_fresh_fibre t
  let τ:=markOld J L t fresh
  let F:Finset K:=(fibreValues τ).erase fresh
  let G:=fun l=>groupLabels J τ l
  let n:=fun l=>Module.finrank K (exteriorBeta T r (G l)).range
  have hDτ:∀l z,z∈D→fibreLin τ l z∈D:=
    markOld_closed J L t fresh hfresh D hDc (code_zero_on_station T r J L hrow)
  have hG0:G fresh=L:=old_group_eq J L hL t fresh hfresh
  have hn0:n fresh=0:=by
    change Module.finrank K (exteriorBeta T r (G fresh)).range=0
    rw [hG0]
    have he:exteriorBeta T r L=0:=by
      ext B j
      exact (Submodule.mem_dualAnnihilator _).mp ((leftApply_zero_iff_ann_rowBank r B.val).mp B.property) _ (hrow j j.property)
    rw [he,LinearMap.range_zero,finrank_bot]
  have hfreshmem:fresh∈fibreValues τ:=by
    obtain ⟨i,hi⟩:=Finset.card_pos.mp (by change 0<L.card;rw [h3];decide)
    exact Finset.mem_image.mpr ⟨⟨i,hL hi⟩,Finset.mem_univ _,by simp [τ,markOld,hi]⟩
  have hnSum:∑l∈F,n l=5:=by
    have hh:=sum_group_beta_rank T r J τ hDτ
    have he:=Finset.sum_erase_add (fibreValues τ) n hfreshmem
    rw [hn0,add_zero,hh,hrank] at he
    exact he
  have hmSum:∑l∈F,(G l).card=13:=by
    have hJc:J.card=16:=by simp [J,Finset.card_sdiff,h5]
    have hh:=sum_group_label_card J τ
    have he:=Finset.sum_erase_add (fibreValues τ) (fun l=>(G l).card) hfreshmem
    rw [hh,hJc,hG0,h3] at he
    change (∑l∈F,(G l).card)+3=16 at he
    omega
  have hle (l:K) (hl:l∈F):2*(G l).card≤5*n l:=by
    have hne:l≠fresh:=(Finset.mem_erase.mp hl).1
    have hdisj:=nonold_group_disjoint J L t fresh l hne
    have hpos:=positive_beta_group_rank T (exact_point_capacity3 h.reverse.rotate (by simp)) (by simp)
      r hr (G l) L h3 hdisj hrow (groupLabels_nonempty_of_tag J τ l (Finset.mem_of_mem_erase hl))
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp (Finset.mem_of_mem_erase hl)
    have hthin:=exact_thin_row_capacity h (by simp) r (wRow T r j) hr (hn j j.property)
      (G l∪I₀) (fun i hi=>by
        rcases Finset.mem_union.mp hi with hh|hh
        · exact nonold_group_row_line T r J L t fresh l hne hsep j hj i hh
        · rw [hplane i hh];exact Submodule.zero_mem _)
    have hd:Disjoint (G l) I₀:=Finset.disjoint_left.mpr
      (fun i hi hj=>(Finset.mem_sdiff.mp (groupLabels_subset J τ l hi)).2 hj)
    rw [Finset.card_union_of_disjoint hd,h5] at hthin
    by_cases h1:n l=1
    · have hh:=rank_one_beta_group_cap T (exact_fullrow_four_capacity h (by simp)) (by simp) r hr (G l) L h3 hdisj hrow h1
      omega
    · by_cases h2:n l=2
      · have hh:=rank_two_beta_group_cap T (exact_fullrow_five_capacity h (by simp)) (by simp) r hr (G l) L h3 hdisj hrow h2
        omega
      · by_cases h3':n l=3
        · have hh:=rank_three_beta_group_cap730 h r hr (G l) L h3 hdisj hrow h3'
          omega
        · change 1≤n l at hpos;omega
  have hsum:=Finset.sum_le_sum hle
  simp_rw [←Finset.mul_sum] at hsum
  rw [hnSum,hmSum] at hsum
  omega

#print axioms rank_three_beta_group_cap730
#print axioms exact_five_stationarity_impossible730
end M3Low223
