import PlaneSixMass730
import PlaneSixCount730
/-! Full exact-six nonselectable plane decomposition. The old
station is marked separately; no global invariance of the full
relation code is assumed, only the weighted hyperplane. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3SharpPlane
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem exact_six_partition730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (a r:(Fin 3→K)) (ha:a≠0) (hr:r≠0)
    (I₀ L:Finset (Fin 21)) (h6:I₀.card=6)
    (hplane:∀i∈I₀,wRow T r i=0)
    (hn:∀i∈Finset.univ\I₀,wRow T r i≠0)
    (hL:activeSlice T (Matrix.vecMulVec a r)=L) (h3:L.card=3)
    (hRank:Module.finrank K (exteriorBeta T r (Finset.univ\I₀)).range=5)
    (X:Fin 21) (hX:X∈L) (hXJ:X∈Finset.univ\I₀)
    (x y:(Fin 3→K))
    (hprobes:let J:=Finset.univ\I₀
      let u:{i // i∈J}→K:=fun j=>T.gamma (Matrix.vecMulVec x r) j
      let v:{i // i∈J}→K:=fun j=>T.gamma (Matrix.vecMulVec y r) j
      let D:Submodule K ({i // i∈J}→K):=(exteriorBeta T r J).range
      let R:=exteriorRelations T J
      (∀i,u i≠0)∧(∀i,v i≠0)∧(∀i j,v i/u i=v j/u j→wRow T r i∈K∙wRow T r j)∧
      D.map (diagLin u)=R⊓(LinearMap.proj ⟨X,hXJ⟩).ker∧
      D.map (diagLin v)=R⊓(LinearMap.proj ⟨X,hXJ⟩).ker):
    ∃H K':Finset (Fin 21),∃w:(Fin 3→K),w≠0∧H.card=7∧K'.card=5∧
      H⊆Finset.univ\I₀∧K'⊆Finset.univ\I₀∧
      (Finset.univ\I₀)\H=L∪K'∧
      (∀i∈H,wRow T r i∈K∙w)∧Module.finrank K (activeU T K')=3:=by
  classical
  let J:=Finset.univ\I₀
  let u:{i // i∈J}→K:=fun j=>T.gamma (Matrix.vecMulVec x r) j
  let v:{i // i∈J}→K:=fun j=>T.gamma (Matrix.vecMulVec y r) j
  let t:=fun j=>v j/u j
  let D:Submodule K ({i // i∈J}→K):=(exteriorBeta T r J).range
  let R:=exteriorRelations T J
  let jX:{i // i∈J}:=⟨X,hXJ⟩
  let E:=R⊓(LinearMap.proj jX).ker
  obtain ⟨hu,hv,hsep,heu,hev⟩:=hprobes
  have hDc:∀l z,z∈D→fibreLin t l z∈D:=diag_code_fibre_closed D E u v hu heu hev
  have hLJ:L⊆J:=by
    intro i hi
    have hh:T.gamma (Matrix.vecMulVec a r) i≠0:=by
      have hh:i∈activeSlice T (Matrix.vecMulVec a r):=by rwa [hL]
      simpa [activeSlice] using hh
    by_contra hn
    have hi0:i∈I₀:=by by_contra he;exact hn (by simp [J,he])
    exact hh (by rw [gamma_outer_wRow,hplane i hi0,zero_dotProduct])
  have hrow:∀i∈L,T.V i∈rowOnlyBank (K∙r):=by
    intro i hi
    have hh:i∈activeSlice T (Matrix.vecMulVec a r):=by rwa [hL]
    exact rankOne_support3_transpose_bank h a r ha hr (by simp) (by rwa [hL]) i hh
  obtain ⟨fresh,hfresh⟩:=exists_fresh_fibre t
  let τ:=markOld J L t fresh
  let F:Finset K:=(fibreValues τ).erase fresh
  let G:=fun l=>groupLabels J τ l
  let n:=fun l=>Module.finrank K (exteriorBeta T r (G l)).range
  let m:=fun l=>(G l).card
  let d:=fun l=>Module.finrank K (activeU T (G l))
  have hDτ:∀l z,z∈D→fibreLin τ l z∈D:=
    markOld_closed J L t fresh hfresh D hDc (code_zero_on_station T r J L hrow)
  have hG0:G fresh=L:=old_group_eq J L hLJ t fresh hfresh
  have hn0:n fresh=0:=by
    change Module.finrank K (exteriorBeta T r (G fresh)).range=0
    rw [hG0]
    have he:exteriorBeta T r L=0:=by
      ext B j
      exact (Submodule.mem_dualAnnihilator _).mp ((leftApply_zero_iff_ann_rowBank r B.val).mp B.property) _ (hrow j j.property)
    rw [he,LinearMap.range_zero,finrank_bot]
  have hXτ:τ jX=fresh:=by simp [τ,markOld,jX,hX]
  have hfreshmem:fresh∈fibreValues τ:=Finset.mem_image.mpr ⟨jX,Finset.mem_univ _,hXτ⟩
  have hnSum:∑l∈F,n l=5:=by
    have hh:=sum_group_beta_rank T r J τ hDτ
    have he:=Finset.sum_erase_add (fibreValues τ) n hfreshmem
    rw [hn0,add_zero,hh,hRank] at he
    exact he
  have hmSum:∑l∈F,m l=12:=by
    have hJc:J.card=15:=by simp [J,Finset.card_sdiff,h6]
    have hh:=sum_group_label_card J τ
    have he:=Finset.sum_erase_add (fibreValues τ) m hfreshmem
    rw [hh,hJc,show m fresh=L.card by dsimp [m];rw [hG0],h3] at he
    change (∑l∈F,m l)+3=15 at he
    omega
  have hne (l:K) (hl:l∈F):l≠fresh:=(Finset.mem_erase.mp hl).1
  have hdis (l:K) (hl:l∈F):Disjoint (G l) L:=nonold_group_disjoint J L t fresh l (hne l hl)
  have hLine (l:K) (hl:l∈F):∃w:(Fin 3→K),w≠0∧∀i∈G l,wRow T r i∈K∙w:=by
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp (Finset.mem_of_mem_erase hl)
    exact ⟨wRow T r j,hn j j.property,nonold_group_row_line T r J L t fresh l (hne l hl) hsep j hj⟩
  have hmass (l:K) (hl:l∈F):d l+n l=m l:=by
    apply local_group_mass730 T r J u τ l hu (fun z hz=>hDτ l z hz)
    exact hyperplane_local_group730 T r J u τ l jX (by rw [hXτ];exact Ne.symm (hne l hl)) heu
  have hpos (l:K) (hl:l∈F):1≤n l:=
    positive_beta_group_rank T (exact_point_capacity3 h.reverse.rotate (by simp)) (by simp)
      r hr (G l) L h3 (hdis l hl) hrow (groupLabels_nonempty_of_tag J τ l (Finset.mem_of_mem_erase hl))
  have hn2 (l:K) (hl:l∈F):2≤n l:=by
    by_contra! hsmall
    have h1:n l=1:=by have hh:=hpos l hl;omega
    have hcap:=rank_one_beta_group_cap T (exact_fullrow_four_capacity h (by simp)) (by simp) r hr (G l) L h3 (hdis l hl) hrow h1
    have hnon:d l≠0:=by
      obtain ⟨i,hi⟩:=groupLabels_nonempty_of_tag J τ l (Finset.mem_of_mem_erase hl)
      have hU:T.U i≠0:=minimal_U_nonzero (exact_minimal21 h (by simp)) i
      intro hz
      have he:activeU T (G l)=⊥:=Submodule.finrank_eq_zero.mp hz
      exact hU (by have hh:=activeU_mem T _ i hi;rw [he] at hh;exact hh)
    have hm2:m l=2:=by have hh:=hmass l hl;change m l≤2 at hcap;omega
    obtain ⟨i,j,hij,hG⟩:=Finset.card_eq_two.mp hm2
    have hi:i∉L:=fun hi=>(Finset.disjoint_left.mp (hdis l hl)) (by rw [hG];simp) hi
    have hj:j∉L:=fun hj=>(Finset.disjoint_left.mp (hdis l hl)) (by rw [hG];simp) hj
    have hd1:d l=1:=by have hh:=hmass l hl;omega
    exact rank_one_group_rebase730 h r hr L h3 hrow i j hij hi hj
      (by rw [←hG];exact hd1) (by rw [←hG];exact h1)
  have hm7 (l:K) (hl:l∈F):m l≤7:=by
    obtain ⟨w,hw,hLine'⟩:=hLine l hl
    have hd:Disjoint (G l) I₀:=Finset.disjoint_left.mpr
      (fun j hj hi=>(Finset.mem_sdiff.mp (groupLabels_subset J τ l hj)).2 hi)
    have hh:=exact_thin_row_capacity h (by simp) r w hr hw (G l∪I₀) (by
      intro i hi
      rcases Finset.mem_union.mp hi with hi|hi
      · exact hLine' i hi
      · rw [hplane i hi];exact Submodule.zero_mem _)
    rw [Finset.card_union_of_disjoint hd,h6] at hh
    change m l+6≤13 at hh
    omega
  have hm2 (l:K) (hl:l∈F) (h2:n l=2):m l≤5:=
    rank_two_beta_group_cap T (exact_fullrow_five_capacity h (by simp)) (by simp) r hr (G l) L h3 (hdis l hl) hrow h2
  obtain ⟨k,l,hkl,hF,h3',h2',h7',h5'⟩:=exact_six_counts730 F n m hn2 hm7 hm2 hnSum hmSum
  have hk:k∈F:=by rw [hF];simp
  have hl:l∈F:=by rw [hF];simp
  obtain ⟨w,hw,hwl⟩:=hLine k hk
  refine ⟨G k,G l,w,hw,h7',h5',groupLabels_subset _ _ _,groupLabels_subset _ _ _,?_,hwl,?_⟩
  · ext i
    constructor
    · intro hi
      let j:{i // i∈J}:=⟨i,(Finset.mem_sdiff.mp hi).1⟩
      have he:τ j≠k:=fun ht=>(Finset.mem_sdiff.mp hi).2 ((groupLabels_mem_iff J τ k j).mpr ht)
      by_cases h0:τ j=fresh
      · exact Finset.mem_union_left _ (hG0 ▸ (groupLabels_mem_iff J τ fresh j).mpr h0)
      · have ht:τ j∈F:=Finset.mem_erase.mpr ⟨h0,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
        rw [hF] at ht
        have h1:τ j∈({l}:Finset K):=(Finset.mem_insert.mp ht).resolve_left he
        exact Finset.mem_union_right _ ((groupLabels_mem_iff J τ l j).mpr (Finset.mem_singleton.mp h1))
    · intro hi
      rcases Finset.mem_union.mp hi with hi|hi
      · exact Finset.mem_sdiff.mpr ⟨hLJ hi,fun hh=>(Finset.disjoint_left.mp (hdis k hk)) hh hi⟩
      · have hj:=groupLabels_subset J τ l hi
        let j:{i // i∈J}:=⟨i,hj⟩
        exact Finset.mem_sdiff.mpr ⟨hj,fun hother=>hkl
          (((groupLabels_mem_iff J τ k j).mp hother).symm.trans ((groupLabels_mem_iff J τ l j).mp hi))⟩
  · have hh:=hmass l hl
    change d l=3
    omega

#print axioms exact_six_partition730
end M3Low223
