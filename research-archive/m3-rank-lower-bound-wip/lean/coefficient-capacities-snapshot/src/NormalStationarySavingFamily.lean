import NormalSavingK2Original
import NormalFixedClasses
import NormalSavingRowPlane
/-! Six one-dimensional stationary physical tests, with disjoint literal
supports and the original full-tape saving constraints. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap M3PlaneFilter
variable {K I J:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [Fintype J]

theorem matrix_in_rowbank_is_outer (r:Fin 3→K) (hr:r≠0)
    (B:Matrix (Fin 3) (Fin 3) K) (hB:B∈stationaryRowBank r) :
    ∃ a:Fin 3→K,B=Matrix.vecMulVec a r:=by
  obtain ⟨q,hq⟩:=exists_nonzero_coord hr
  let a:Fin 3→K:=fun p=>B p q/r q
  refine ⟨a,?_⟩
  ext p j
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hB p)
  have hh:=congrFun hc q
  have hj:=congrFun hc j
  change c*r q=B p q at hh
  change c*r j=B p j at hj
  change B p j=(B p q/r q)*r j
  rw [← hh,mul_div_cancel_right₀ _ hq,hj]

structure StationarySavingFamily (R:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (eta:Fin 3→K) (J:Type*) [Fintype J] where
  G:J→Finset I
  a:J→Fin 3→K
  r:J→Fin 3→K
  six:Fintype.card J=6
  a_nonzero:∀ j,a j≠0
  r_nonzero:∀ j,r j≠0
  disjoint:Pairwise (fun i j=>Disjoint (G i) (G j))
  card_bounds:∀ j,2≤(G j).card∧(G j).card≤3
  support:∀ j,G j=(by classical exact Finset.univ.filter (fun i=>R.gamma (Matrix.vecMulVec (a j) (r j)) i≠0))
  low:∀ j i,i∈G j→(R.U i).rank≤1
  physical_span:R.physicalE eta=Submodule.span K (Set.range (fun j=>Matrix.vecMulVec (a j) (r j)))
  saving_normal:∀ j,(G j).card=2→∃ t:Fin 3→K,t≠0∧
      N⊓stationaryRowBank (r j)=K∙(Matrix.vecMulVec t (r j))∧
      ∀ i∈G j,R.V i∈N⊔stationaryRowBank (r j)
  saving_distinct:∀ j k,j≠k→(G j).card=2→(G k).card=2→K∙r j≠K∙r k

set_option backward.isDefEq.respectTransparency false in
theorem normal_stationary_saving_family
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (L:Finset I) (hL:6≤L.card) (N:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hN:Module.finrank K N=3) (hDel:∀ i∈L,T.V i∈N)
    (hRect:∀ r:Fin 3→K,r≠0→N≠rowOnlyBank (P:=Fin 3) (K∙r))
    (c:residualLabels L→K) (hc:∀ i,c i≠0)
    (R:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (residualLabels L))
    (hRdef:R=(T.onFinset (Finset.univ\L)).rescaleU c)
    (hR:R.RestrictedExact (normalTests N)) (hγ:Function.Injective R.gammaLin)
    (eta u₀:Fin 3→K) (heta0:eta≠0) (heta:Disjoint N (normalColumnBank eta))
    (h1:∀ i,R.maskLin eta u₀ i=1) (hgen:MMRank.MatrixDirectionGeneric R.U eta)
    (hd:Module.finrank K (R.conductorD eta)=6) (heq:R.conductorD eta=R.conductorE eta) :
    Nonempty (StationarySavingFamily R N eta ↥(activeMaskClasses (R.maskForm eta) (R.conductorD eta))) := by
  classical
  subst R
  let R:=(T.onFinset (Finset.univ\L)).rescaleU c
  let p:=R.maskForm eta
  let D:=R.conductorD eta
  let J:=↥(activeMaskClasses p D)
  let S:=fun j:J=>MMRank.coordinateSection K D (maskClassSet p j.val)
  have hOne:1∈R.maskSpace eta:=⟨u₀,funext h1⟩
  have hinv:=normal_stationary_invariance R eta heq
  have hS0(j:J):S j≠⊥:=(Finset.mem_filter.mp j.property).2
  have hcapU:∀ a:Fin 3→K,a≠0→∀ G:Finset (residualLabels L),(∀ i∈G,R.U i∈normalColumnBank a)→G.card≤3:=
    original_point_residual_capacity h hI L c hc
  have hcapV:∀ G:Finset (residualLabels L),∀ H:Submodule K (Fin 3→K),Module.finrank K H≤2→N≤rowOnlyBank (P:=Fin 3) H→
      (∀ i∈G,R.V i∈rowOnlyBank (P:=Fin 3) H)→G.card≤2:=
    original_plane_residual_capacity h hI L hL N hN hRect hDel
  have hclass(j:J):∃ (d:residualLabels L→K) (a r:Fin 3→K) (G:Finset (residualLabels L)),
      d∈S j∧d≠0∧a≠0∧r≠0∧S j=K∙d∧R.gamma (Matrix.vecMulVec a r)=d∧
      G=Finset.univ.filter (fun i=>d i≠0)∧G.card≤3∧∀ i∈G,R.maskForm eta i=j.val∧(R.U i).rank≤1:=
    normal_stationary_class_one hR hN hRect hγ eta u₀ heta0 heta h1 hgen hcapU hcapV j.val (S j) rfl (hS0 j)
  choose w a r G hw hw0 ha hr hSec hC hG hHi hlow using hclass
  have hSix:Fintype.card J=6:=by
    rw [Fintype.card_coe,activeMaskClasses_card p D hinv,hd]
    intro f hf
    let j:J:=⟨f,hf⟩
    change Module.finrank K (S j)=1
    rw [hSec j,finrank_span_singleton (hw0 j)]
  have hDisj:Pairwise fun i j=>Disjoint (G i) (G j):=
    stationary_group_support_disjoint p D G (fun f i hi=>(hlow f i hi).1)
  have hG0(j:J):(G j).Nonempty:=by
    obtain ⟨i,hi⟩:=exists_nonzero_coord (hw0 j)
    exact ⟨i,by rw [hG];exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hSup(j:J):∀ i∉G j,R.gamma (Matrix.vecMulVec (a j) (r j)) i=0:=by
    intro i hi
    rw [hC]
    by_contra hn
    exact hi (by rw [hG]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  have hActive(j:J):∀ i∈G j,R.gamma (Matrix.vecMulVec (a j) (r j)) i≠0:=by
    intro i hi
    rw [hC]
    rw [hG] at hi
    exact (Finset.mem_filter.mp hi).2
  have hSaving(j:J) (hj:(G j).card≤2): (G j).card=2∧
      Module.finrank K ↥(N⊓stationaryRowBank (r j))=1∧∀ i∈G j,R.V i∈N⊔stationaryRowBank (r j):=by
    have hb:=normal_stationary_rowbank_saving hR hN hRect (G j) hj (a j) (r j) (ha j) (hr j) (hSup j)
    have hk:Module.finrank K ↥(N⊓stationaryRowBank (r j))=1:=by
      by_contra hn
      exact normal_saving_k2_original_impossible h hI L hL N hN hDel c hc R rfl hR
        (a j) (r j) (hr j) (G j) hj (hG0 j) (hSup j) (hActive j) (by omega)
    obtain ⟨hc,hv⟩:=hb.2.2 hk
    exact ⟨hc,hk,hv⟩
  have hBounds(j:J):2≤(G j).card∧(G j).card≤3:=by
    refine ⟨?_,hHi j⟩
    by_contra hn
    have hh:=(hSaving j (by omega)).1
    omega
  have hNormal(j:J) (hj:(G j).card=2):∃ t:Fin 3→K,t≠0∧
        N⊓stationaryRowBank (r j)=K∙(Matrix.vecMulVec t (r j))∧∀ i∈G j,R.V i∈N⊔stationaryRowBank (r j):=by
    obtain ⟨_,hk,hv⟩:=hSaving j (by omega)
    let M:=N⊓stationaryRowBank (r j)
    have hn:M≠⊥:=by intro he;change Module.finrank K M=1 at hk;rw [he,finrank_bot] at hk;omega
    obtain ⟨A,hA,hA0⟩:=M.ne_bot_iff.mp hn
    obtain ⟨t,ht⟩:=matrix_in_rowbank_is_outer (r j) (hr j) A hA.2
    have ht0:t≠0:=by intro hz; rw [ht,hz,Matrix.zero_vecMulVec] at hA0; exact hA0 rfl
    have he:K∙A=M:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hA)
      (by rw [finrank_span_singleton hA0]; exact hk.le)
    exact ⟨t,ht0,ht ▸ he.symm,hv⟩
  have hDistinct(j k:J) (hjk:j≠k) (hj:(G j).card=2) (hk:(G k).card=2):K∙r j≠K∙r k:=by
    intro hline
    let M:=N⊔stationaryRowBank (r j)
    obtain ⟨_,hn1,hv1⟩:=hSaving j (by omega)
    obtain ⟨_,hn2,hv2⟩:=hSaving k (by omega)
    have hM:Module.finrank K M≤5:=by
      have hh:=Submodule.finrank_sup_add_finrank_inf_eq N (stationaryRowBank (r j))
      rw [hN,stationaryRowBank_dim _ (hr j),hn1] at hh
      change Module.finrank K M+1=6 at hh
      omega
    have hrow:stationaryRowBank (r j)=stationaryRowBank (r k):=by unfold stationaryRowBank;rw [hline]
    have hcap:=original_five_bank_extra_capacity h hI L hL M hM (fun i hi=>(le_sup_left : N≤M) (hDel i hi))
      (G j∪G k) (fun i hi=>by
        rcases Finset.mem_union.mp hi with hi|hi
        · exact hv1 i hi
        · rw [show M=N⊔stationaryRowBank (r k) from congrArg (N⊔·) hrow]
          exact hv2 i hi)
    rw [Finset.card_union_of_disjoint (hDisj hjk),hj,hk] at hcap
    omega
  let E0:=Submodule.span K (Set.range (fun j:J=>Matrix.vecMulVec (a j) (r j)))
  have hWords:D≤E0.map R.gammaLin:=by
    apply invariant_le_of_class_le_literal p D _ hinv
    intro i d hd hm
    by_cases hz:d=0
    · rw [hz]; exact Submodule.zero_mem _
    have hSecd:d∈MMRank.coordinateSection K D (maskClassSet p (p i)):=by
      apply MMRank.mem_coordinateSection.mpr
      refine ⟨hd,fun j hj=>?_⟩
      have hh:=congrFun hm j
      simpa [classMask,show p j≠p i from hj] using hh.symm
    have hSnot:MMRank.coordinateSection K D (maskClassSet p (p i))≠⊥:=by
      intro he; rw [he,Submodule.mem_bot] at hSecd; exact hz hSecd
    let j:J:=⟨p i,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hSnot⟩⟩
    change d∈S j at hSecd
    rw [hSec j] at hSecd
    obtain ⟨c',hc'⟩:=Submodule.mem_span_singleton.mp hSecd
    rw [← hc',← hC j]
    exact Submodule.smul_mem _ _ ⟨_,Submodule.subset_span ⟨j,rfl⟩,rfl⟩
  have hE0:R.physicalE eta=E0:=by
    apply le_antisymm
    · intro C hC'
      have hD:R.gamma C∈D:=by change R.gamma C∈R.conductorD eta; rw [heq]; exact hC'
      obtain ⟨C',hC0,hCeq⟩:=hWords hD
      exact hγ hCeq ▸ hC0
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change R.gamma (Matrix.vecMulVec (a j) (r j))∈R.conductorE eta
      rw [← heq,hC]
      exact (MMRank.mem_coordinateSection.mp (hw j)).1
  refine ⟨⟨G,a,r,hSix,ha,hr,hDisj,hBounds,?_,?_,hE0,hNormal,hDistinct⟩⟩
  · intro j; rw [hG,hC]
  · intro j i hi; exact (hlow j i hi).2

#print axioms normal_stationary_saving_family
end M3Foundation
