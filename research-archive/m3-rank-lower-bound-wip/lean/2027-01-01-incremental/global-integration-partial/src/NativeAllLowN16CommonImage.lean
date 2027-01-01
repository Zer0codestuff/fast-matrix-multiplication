import N16CommonImageResponse
import FrobNormalDimension
import FullSplitTwoFull
import NativeAnyLowResponse

/-! Universal native count16 terminal once the enlarged normal bank has a
constant-rank-two common image plane. Literal defect rows annihilate
that plane's active responses, hence all five inactive U factors
are singular and the exact split rank bound fails. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

theorem native_allLow16_commonImage_impossible
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I=21)
    (E E':Submodule K (MatThree K)) (he:Module.finrank K E=5) (he':Module.finrank K E'=7) (hEE':E≤E')
    (G:Finset I) (hG:G.card=16) (hE:supported T G E)
    (a b:I→Fin 3→K)
    (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (hV:∀ i∈G,∀ q:Fin 3,Matrix.vecMulVec (a i) (fun s=>T.V i q s)∈E')
    (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H=2)
    (hImage:∀ X:MatThree K,X∈transposeE (frobNormalBank E')→X≠0→X.mulVecLin.range=H) : False := by
  let Cb:=Module.finBasisOfFinrankEq K E he
  let C:Fin 5→MatThree K:=fun j=>(Cb j).val
  have hCm:∀ j,C j∈E:=fun j=>(Cb j).property
  have hCI:LinearIndependent K C:=Cb.linearIndependent.map' E.subtype (LinearMap.ker_eq_bot.mpr E.subtype_injective)
  let J:={i // i∈(Finset.univ\G : Finset I)}
  let L:=transposeE (frobNormalBank E)
  let M:=transposeE (frobNormalBank E')
  have hL:Module.finrank K L=4 := by have hh:=physicalNormalBank_finrank E;change Module.finrank K L+Module.finrank K E=9 at hh;omega
  have hM:Module.finrank K M=2 := by have hh:=physicalNormalBank_finrank E';change Module.finrank K M+Module.finrank K E'=9 at hh;omega
  have hML:M≤L := by
    rintro X ⟨N,hN,rfl⟩
    refine ⟨N,?_ ,rfl⟩
    apply (mem_frobNormalBank_iff _ _).mpr
    intro C hC
    exact (mem_frobNormalBank_iff E' N).mp hN C (hEE' hC)
  have hJ:Fintype.card J=5:=by rw [Fintype.card_coe,Finset.card_sdiff_of_subset (Finset.subset_univ G),Finset.card_univ,hi,hG]
  let W:J→MatThree K:=fun j=>T.W j.val
  have hspan:Submodule.span K (Set.range W)=L:=low_support_inactive_normal_span T hT E he G (by omega) hE a b hU
  have hW:∀ i∉G,T.W i∈L := by
    intro i hiG
    let j:J:=⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hiG⟩⟩
    rw [←hspan]
    exact Submodule.subset_span ⟨j,rfl⟩
  let bank:(J→K)→ₗ[K]L:=bankMap (fun j=> (⟨W j,hW j.val (Finset.mem_sdiff.mp j.property).2⟩:L))
  have hs:Function.Surjective bank:=bankMap_subtype_surjective L W _ hspan
  have hbankVal:∀ v,(bank v).val=∑ i:J,v i • T.W i.val := by
    intro v
    change ((∑ j:J,v j • (⟨W j,hW j.val (Finset.mem_sdiff.mp j.property).2⟩:L):L):MatThree K)=_
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    rfl
  have hk:Module.finrank K bank.ker=1 := by
    have hh:=bank.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_fintype_fun_eq_card,hJ,hL] at hh
    omega
  have hk0:bank.ker≠⊥:=by intro he;rw [he,finrank_bot] at hk;omega
  obtain ⟨mu,hmu,hmu0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hk0
  have hker:bank.ker=K∙mu:=by
    symm
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hmu)
    rw [finrank_span_singleton hmu0,hk]
  let R:=activeResponseSpace T G a L
  let d:=Module.finrank K R
  let B:=Module.finBasisOfFinrankEq K R (rfl:Module.finrank K R=d)
  have hd:d≤1 := by
    have h:=native_activeResponseSpace_dimension T hT E G hE a b hU C hCm hCI
    change d+15≤G.card at h
    omega
  obtain ⟨sigma,ell,Z,hsec,hresp⟩:=inactive_oneRelation_native_response T hT G a b hU L hW B bank hs hbankVal mu hmu0 hker
  let P:=activeResponseMatrix T G a L B
  have hP:∀ X:M,P ⟨X.val,hML X.property⟩=0 := by
    intro X
    have hWord(p:Fin 3):activeResponseWordLin T G a L p ⟨X.val,hML X.property⟩=0 := by
      apply Subtype.ext
      funext i
      have hh:=physical_normal_trace_zero E' X.val X.property
        (Matrix.vecMulVec (a i.val) (fun s=>T.V i.val p s)) (hV i.val i.property p)
      change (T.V i.val).mulVec (X.val.mulVec (a i.val)) p=0
      change (∑ q:Fin 3,∑ s:Fin 3,(a i.val q*T.V i.val p s)*X.val s q)=0 at hh
      simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
      rw [Finset.sum_comm] at hh
      convert hh using 1
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro s _
      ring
    ext p q
    change B.repr (activeResponseWordLin T G a L p ⟨X.val,hML X.property⟩) q=0
    rw [hWord,map_zero,Finsupp.zero_apply]
  have hsing:=oneRelation_commonImage_inactive_singular L M hML hM H hH
    (fun X hX=>hImage X.val X.property (fun he=>hX (Subtype.ext he)))
    bank sigma hsec mu hmu0 hker P hd hP ell Z (fun j=>T.U j.val) (fun j=>T.V j.val) hresp
  have hInactive(i:I)(hi:i∉G):(T.U i).rank≤2:=hsing ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hActive(i:I)(hi:i∈G):(T.U i).rank≤1:=by rw [hU i hi];exact Matrix.rank_vecMulVec_le _ _
  have hsum:∑ i,(T.U i).rank≤26 := by
    rw [←Finset.sum_add_sum_compl G]
    have h0:∑ i∈G,(T.U i).rank≤G.card:=by
      calc _≤∑ _i∈G,1:=Finset.sum_le_sum hActive
           _=_:=by simp
    have h1:∑ i∈Gᶜ,(T.U i).rank≤2*(21-G.card):=by
      calc _≤∑ _i∈Gᶜ,2:=Finset.sum_le_sum (fun i hi=>hInactive i (Finset.mem_compl.mp hi))
           _=_:=by simp [Finset.card_compl,hi,mul_comm]
    omega
  have hr:27≤∑ i,(T.U i).rank:=by
    have hh:=hT.rotate.rotate.split_rank_bound
    simpa [MatrixTape.rotate] using hh
  omega

set_option pp.fullNames true
#print axioms native_allLow16_commonImage_impossible
end M3Integration
