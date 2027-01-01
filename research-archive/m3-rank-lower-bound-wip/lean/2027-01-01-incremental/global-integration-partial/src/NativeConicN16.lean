import N16RankOneQuotient
import FixedConicZeroDefect16
import NativeHankelSymmetric16
import FixedConicBankFromFibres
import DefectRelationGroups
import DefectRankOneCoordinate
import N16NormalPlaneFromNodes
import NativeConicN16CommonImage
import ConicFirstGaugeNormal

/-! Complete fixed all-low active-count16 case split in affine
physical coordinates, including symmetric, all three physical
row-defect quotient ranks, and transport from an arbitrary first
physical chart. Source-only until all dependencies pass Lean. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

theorem native_fixed_allLow_conic16_canonical_impossible
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I=21)
    (hnone:∀ G:Finset I,¬ CAtom T G)
    (E:Submodule K (MatThree K)) (he:Module.finrank K E=5)
    (F:MatThree K→ₗ[K]Matrix (Fin 2) (Fin 2) K) (hF:normalDetGuard (frobNormalBank E) F)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b:I→Fin 3→K)
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (affineQuad (t (g i))) (b i))
    (ht:Function.Injective t) (hn:8≤n) (hact:∀ j:Fin n,∃ i:I,g i=j∧w i≠0)
    (hs:(activeConicSupport w).card=16) (hE:supported T (activeConicSupport w) E)
    (C:Fin 5→MatThree K) (hC:∀ p,T.gamma (C p)=conicWord g w t p)
    (hCm:∀ p,C p∈E) (hCI:LinearIndependent K C) : False := by
  classical
  let G:=activeConicSupport w
  let a:I→Fin 3→K:=fun i=>affineQuad (t (g i))
  let A:(Fin 3→K)≃ₗ[K](Fin 3→K):=LinearEquiv.refl K _
  have hm:=exact_length21_minimal hT (by decide) (by decide) (by decide) hi.le
  have hV0:∀ i,T.V i≠0:=by intro i h;apply hm.no_zero_product i;intro p q q' s s' p';rw [h];simp
  have hU':∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i):=fun i hi=>hU i (Finset.mem_filter.mp hi).2
  rcases restricted_split_low_defect_one T hT E G hE a b hU'
      (by change (activeConicSupport w).card≤Fintype.card (Fin 3)*Module.finrank K E+1;rw [hs,he,Fintype.card_fin]) with hf | hd
  · exact fixed_allLow_conic_zeroDefect16_impossible T hT hi E he F hF g w t b A hU ht (by omega) hact hs hE
      (fun i hi=>hf i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
  · obtain ⟨j,hj,k,⟨q0,hbad⟩,hProj⟩:=hd
    obtain ⟨hrel,hkj⟩:=conic_common_defect_in_relation_kernel T hT E G hE a g w t b hU' C hC hCm j hj k q0 hbad hProj
    have hkernel:Module.finrank K (conicSplitRowMatrix G g w t b).transpose.mulVecLin.ker=1 := by
      have hh:=conic_split_relation_kernel_dim T hT E G hE a g w t b hU' C hC hCm hCI
      change Module.finrank K (conicSplitRowMatrix G g w t b).transpose.mulVecLin.ker+15=(activeConicSupport w).card at hh
      omega
    let P:Finset (Fin n):=(Finset.univ.filter (fun i:{i // i∈G}=>k i.val≠0)).image (fun i=>g i.val)
    have hPact(j:Fin n)(hj:j∈P):∃ i:I,g i=j∧w i≠0∧k i≠0 := by
      obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hj
      exact ⟨i.val,he,(Finset.mem_filter.mp i.property).2,(Finset.mem_filter.mp hi).2⟩
    have hPk(i:I)(hi:w i≠0)(hk:k i≠0):g i∈P:=Finset.mem_image.mpr
      ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,rfl⟩
    have hp0:(fun i:{i // i∈G}=>k i.val)≠0:=fun he=>hkj (congrFun he ⟨j,hj⟩)
    have hP:=split_relation_groups_one_or_six (fun i:{i // i∈G}=>g i.val) (fun i=>w i.val) (fun i=>k i.val) t ht (fun i=>b i.val)
      (conicSplitRowMatrix G g w t b) (fun _ _=>rfl) hrel hp0 hkernel
    change P.card=1∨6≤P.card at hP
    rcases hP with hP1|hP6
    · let S:=Pᶜ.image t
      have hS:7≤S.card:=by rw [Finset.card_image_of_injective _ ht,Finset.card_compl,Fintype.card_fin,hP1];omega
      have hFib(z:K)(hz:z∈S):∃ r:Fin 3→K,r≠0∧Matrix.vecMulVec (A (affineQuad z)) r∈E := by
        obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp hz
        obtain ⟨i,hi,hw⟩:=hact l
        have hki:k i=0:=by by_contra hn;exact (Finset.mem_compl.mp hl) (hi ▸ hPk i hw hn)
        obtain ⟨q,hq⟩:∃ q:Fin 3,(fun s=>T.V i q s)≠0:=by by_contra! h;apply hV0 i;ext p s;exact congrFun (h p) s
        have hh:=hProj i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩) q
        rw [hki,zero_smul,sub_zero] at hh
        exact ⟨fun s=>T.V i q s,hq,by simpa [a,A,hi] using hh⟩
      obtain ⟨B,hBank⟩:=fixed_conic_bank_from_fibres E he F hF A S hS hFib
      exact fixed_allLow_matchedHankel16_impossible T hT hi hnone E g w t b hE A B hBank hU ht (by omega) hact hs C hC hCm
    · let E':=defectDyadSpace E (a j) (T.V j)
      have hEE':E≤E':=le_sup_left
      obtain ⟨hE'lo,hE'hi⟩:=defectDyadSpace_dim_bounds E he (a j) (T.V j) ⟨q0,hbad⟩
      change 6≤Module.finrank K E' at hE'lo
      change Module.finrank K E'≤8 at hE'hi
      have hVE:∀ i∈G,∀ q:Fin 3,Matrix.vecMulVec (a i) (fun s=>T.V i q s)∈E':=
        fun i hi=>literal_rows_in_defectDyadSpace E (a j) (a i) (T.V j) (T.V i) (k i) (hProj i hi)
      by_cases h6:Module.finrank K E'=6
      · obtain ⟨Z,ell,hZ,hell,hZrow⟩:=defectRowQuotient_rankOne E he (a j) (T.V j) h6 q0 hbad
        let L:=frobNormalBank E'
        have hL:Module.finrank K L=3:=by have hh:=frobNormalBank_finrank_add E';change Module.finrank K L+Module.finrank K E'=9 at hh;omega
        let B:=Module.finBasisOfFinrankEq K L hL
        let N:Fin 3→MatThree K:=fun j=>(B j).val
        have hN:LinearIndependent K N:=B.linearIndependent.map' L.subtype (LinearMap.ker_eq_bot.mpr L.subtype_injective)
        exact fixed_n16_rankOneQuotient_impossible T hT hi E E' hEE' F hF N hN (fun j=>(B j).property)
          g w k t ht hn hact (fun i _=>hV0 i) Z hZ ell hell
          (fun i hi=>literal_defect_rowCoordinate E (a j) (a i) (T.V j) (T.V i) (k i) Z ell
            (hProj i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)) hZrow)
          (fun i hi=>hVE i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)) P hP6 hPact
      · obtain ⟨S,hS,hS6⟩:=Finset.exists_subset_card_eq hP6
        let e:{l // l∈S}≃Fin 6:=Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hS6])
        let z:Fin 6→K:=fun l=>t (e.symm l).val
        have hz:Function.Injective z:=ht.comp (Subtype.val_injective.comp e.symm.injective)
        choose i hiG hwi hki using hPact
        let sel(l:Fin 6):I:=i (e.symm l).val (hS (e.symm l).property)
        have hsel(l:Fin 6):a (sel l)=affineQuad (z l) := by change affineQuad (t (g (sel l)))=_;rw [hiG (e.symm l).val (hS (e.symm l).property)]
        have hselG(l:Fin 6):sel l∈G:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwi _ _⟩
        have hselk(l:Fin 6):k (sel l)≠0:=hki _ _
        by_cases h7:Module.finrank K E'=7
        · have hNode(l:Fin 6):∃ N:MatThree K,N∈frobNormalBank E'∧N≠0∧N.transpose.mulVec (affineQuad (z l))=0 := by
            obtain ⟨N,hN,hN0,hNa⟩:=defectProjecting_normal_exists E he (a j) (a (sel l)) (T.V j) (T.V (sel l)) (k (sel l)) (hselk l)
              (hProj (sel l) (hselG l))
            rw [hsel l] at hNa
            exact ⟨N,hN,hN0,hNa⟩
          obtain ⟨H,hH,hImage⟩:=defect_enlarged_normal_commonImage E E' hEE' h7 F hF z hz hNode
          exact native_count16_commonImage_impossible T hT hi E E' he h7 hEE' G hs hE a b g w t hU' hVE C hC hCm hCI H hH hImage
        · have h8:Module.finrank K E'=8:=by omega
          let e3:Fin 3→Fin 6:=Fin.castLE (by decide)
          exact maximal_rowDefect_quotient_impossible E he (a j) (T.V j) h8 (z ∘ e3) (hz.comp (Fin.castLE_injective (by decide)))
            (fun l=>T.V (sel (e3 l))) (fun l=>k (sel (e3 l))) (fun l=>hselk (e3 l))
            (fun l q=>by simpa only [Function.comp_apply,←hsel (e3 l)] using hProj (sel (e3 l)) (hselG (e3 l)) q)

theorem firstChart_dyad_inverse
    (A:(Fin 3→K)≃ₗ[K](Fin 3→K)) (C:MatThree K) :
    dyadGauge A (LinearEquiv.refl K _) (dyadGauge A.symm (LinearEquiv.refl K _) C)=C := by
  ext p q
  exact congrFun (A.apply_symm_apply (fun j=>C j q)) p

theorem native_fixed_allLow_conic16_impossible
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I=21)
    (hnone:∀ G:Finset I,¬ CAtom T G)
    (E:Submodule K (MatThree K)) (he:Module.finrank K E=5)
    (F:MatThree K→ₗ[K]Matrix (Fin 2) (Fin 2) K) (hF:normalDetGuard (frobNormalBank E) F)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b:I→Fin 3→K)
    (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i))
    (ht:Function.Injective t) (hn:8≤n) (hact:∀ j:Fin n,∃ i:I,g i=j∧w i≠0)
    (hs:(activeConicSupport w).card=16) (hE:supported T (activeConicSupport w) E)
    (C:Fin 5→MatThree K) (hC:∀ p,T.gamma (C p)=conicWord g w t p)
    (hCm:∀ p,C p∈E) (hCI:LinearIndependent K C) : False := by
  let B:(Fin 3→K)≃ₗ[K](Fin 3→K):=LinearEquiv.refl K _
  let T':=matchedHankelTape T A B
  let E':=firstChartSpace E A
  let F':=F.comp (leftNormalGauge A)
  let C':Fin 5→MatThree K:=fun p=>dyadGauge A.symm B (C p)
  have he':Module.finrank K E'=5:=by rw [show E'=firstChartSpace E A from rfl,firstChartSpace,LinearEquiv.finrank_map_eq,he]
  have hC':∀ p,T'.gamma (C' p)=conicWord g w t p := by
    intro p
    funext i
    rw [matchedHankelTape_gamma]
    change T.gamma (dyadGauge A B (dyadGauge A.symm B (C p))) i=_
    rw [show dyadGauge A B (dyadGauge A.symm B (C p))=C p from firstChart_dyad_inverse A _,hC]
  have hCm':∀ p,C' p∈E':=fun p=>⟨C p,hCm p,rfl⟩
  have hCI':LinearIndependent K C':=hCI.map' (dyadGauge A.symm B).toLinearMap
    (LinearMap.ker_eq_bot.mpr (dyadGauge A.symm B).injective)
  have hE':supported T' (activeConicSupport w) E' := by
    intro D hD i hiG
    obtain ⟨D0,hD0,rfl⟩:=hD
    rw [matchedHankelTape_gamma]
    change T.gamma (dyadGauge A B (dyadGauge A.symm B D0)) i=0
    rw [show dyadGauge A B (dyadGauge A.symm B D0)=D0 from firstChart_dyad_inverse A _]
    exact hE D0 hD0 i hiG
  have hU':∀ i,w i≠0→T'.U i=Matrix.vecMulVec (affineQuad (t (g i))) (b i) := by
    intro i hi
    change gaugeMatrix A.symm*T.U i=_
    rw [hU i hi,Matrix.mul_vecMulVec,gaugeMatrix_mulVec,A.symm_apply_apply]
  have hn':∀ G:Finset I,¬CAtom T' G:=fun G h=>hnone G (matchedHankelTape_atom_transport T A B G h)
  exact native_fixed_allLow_conic16_canonical_impossible T' (matchedHankelTape_exact T hT A B) hi hn'
    E' he' F' (firstChart_normalDetGuard E A F hF) g w t b hU' ht hn hact hs hE' C' hC' hCm' hCI'

set_option pp.fullNames true
#print axioms native_fixed_allLow_conic16_canonical_impossible
#print axioms firstChart_dyad_inverse
#print axioms native_fixed_allLow_conic16_impossible
end M3Integration
