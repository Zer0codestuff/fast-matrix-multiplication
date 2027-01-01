import RegularI5CommonLeftConnector
import RegularI5TwoQuotient
import RegularTwoRulingNative
import RegularI4Q5Projection
import RegularRulingWord
/-! Complete I5 q5 projected rank≤2 branch, including arbitrary
inactive labels: either a non-collinear active left pair or the native
common-left obstruction. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I : Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.q5_I5_projected_rank_le_two_impossible
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (heta:eta≠0) (G:Finset I) (hI:Fintype.card I≤21) (hG:(Gᶜ).card=5)
    (hB:Function.Injective (partialBetaLin T G)) (a s kMask k:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ) (hcap:EvalPointCapacity T eta)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB kMask wf).val=Matrix.vecMulVec k c.f)
    (hg:(PartialRep T eta G hB kMask wg).val=Matrix.vecMulVec k c.g)
    (hzero:∀ (w : partialSecondConductor T eta G) i,i∉G→T.beta (PartialRep T eta G hB kMask w).val i=0)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hgen:FixedResponderMomentGeneric T eta a k) (hm:∀ i∈G,T.maskLin eta kMask i≠0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hq:Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=5)
    (hIgen:InactiveColumnGeneric T.V eta) (hpair:BetaLiteralPairOnEta T eta) (hVnz:∀ i,T.V i≠0)
    (hL:Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg))≤2) : False := by
  classical
  by_cases hex:∃ j:G,partialWordVector T eta G wf wg j≠0∧(T.W j.val).mulVec a≠0
  · obtain ⟨j0,hb0,hj0⟩:=hex
    by_cases hActivePair:∃ j1:G,partialWordVector T eta G wf wg j1≠0∧(T.W j1.val).mulVec a∉K∙(T.W j0.val).mulVec a
    · obtain ⟨j1,hb1,hj1⟩:=hActivePair
      exact c.projected_rank_two_active_pair_impossible heta G hB a kMask k ha hk wf wg hf hg hzero hV hgen hm j0 j1 hj0 hj1 hb0 hb1 hL
    · push Not at hActivePair
      exact c.q5_I5_projected_common_left_impossible heta hI G hG hB a s kMask k ((T.W j0.val).mulVec a) ha hs hk hj0 h3 hsub hcap wf wg hf hg hV hgen hframe hq hIgen hpair hVnz hActivePair
  · push Not at hex
    apply c.q5_I5_projected_common_left_impossible heta hI G hG hB a s kMask k (unitVec 0) ha hs hk (unitVec_nonzero 0) h3 hsub hcap wf wg hf hg hV hgen hframe hq hIgen hpair hVnz
    intro i hi
    rw [hex i hi]
    exact Submodule.zero_mem _

theorem exact_old_moment_kernel_no_inactive
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta k:Fin 3→K)
    (G:Finset I) (hG:10≤G.card) (hcap:EvalPlaneCapacity T eta)
    (wf wg:partialSecondConductor T eta G)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hker:(partialSecondSpanMap T eta G).ker=(retainedMomentMap T eta k G).range)
    (hm:∀ i∈G,T.maskLin eta k i≠0):∀ i:G,partialWordVector T eta G wf wg i≠0:=by
  classical
  intro i hz
  have hf:wf.val i=0:=congrFun hz 0
  have hg:wg.val i=0:=congrFun hz 1
  have hW(w:partialSecondConductor T eta G):w.val i=0:=by
    obtain ⟨x,y,rfl⟩:=hframe w
    simp [hf,hg]
  have hK:Pi.single i (1:K)∈(partialSecondSpanMap T eta G).ker:=by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro w
    change (∑ j:G,((Pi.single i (1:K):G→K) j*w.val j)•T.W j.val)=0
    simp [Pi.single_apply,ite_mul,ite_smul,hW]
  rw [hker] at hK
  obtain ⟨u,hu⟩:=hK
  have hu0:u≠0:=by
    intro he
    rw [he,map_zero] at hu
    have hh:=congrFun hu i
    simpa [Pi.single_apply] using hh
  have he:∀ j∈G.erase i.val,T.maskLin eta u j=0:=by
    intro j hj
    let jG:G:=⟨j,(Finset.mem_erase.mp hj).2⟩
    have hne:jG≠i:=fun hh=>(Finset.mem_erase.mp hj).1 (congrArg Subtype.val hh)
    have hh:=congrFun hu jG
    change T.maskLin eta k j*T.maskLin eta u j=(Pi.single i (1:K):G→K) jG at hh
    rw [Pi.single_eq_of_ne hne] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hm j (Finset.mem_erase.mp hj).2)
  have hc:=hcap (dotLin u).ker (dotLin_kernel_finrank_two u hu0) (G.erase i.val)
    (fun j hj=>by change dotProduct u ((T.U j).mulVec eta)=0;rw [←T.maskLin_dot];exact he j hj)
  rw [Finset.card_erase_of_mem i.property] at hc
  omega

theorem RegularResponseRows.q5_I5_rank_three_and_ruling
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact}
    {eta:Fin 3→K} {z:T.secondZ eta} {A B:Matrix (Fin 3) (Fin 3) K}
    (c:RegularResponseRows h eta z A B) (heta:eta≠0) (hI:Fintype.card I≤21) (G:Finset I) (hG:Gᶜ.card=5) (hg16:G.card=16)
    (hB:Function.Injective (partialBetaLin T G)) (a s k:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ) (hcap:EvalPointCapacity T eta) (hplane:EvalPlaneCapacity T eta)
    (hquot:TwoTransverseQuotientRows T eta a G)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB k wf).val=Matrix.vecMulVec k c.f)
    (hg:(PartialRep T eta G hB k wg).val=Matrix.vecMulVec k c.g)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB k w).val i=0)
    (hV:∀ i∉G,(T.V i).mulVec k=0) (hgen:FixedResponderMomentGeneric T eta a k) (hm:∀ i∈G,T.maskLin eta k i≠0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hq:Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=5)
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=5)
    (hIgen:InactiveColumnGeneric T.V eta) (hpair:BetaLiteralPairOnEta T eta) (hVnz:∀ i,T.V i≠0)
    (hCross:FixedCrossRankGeneric T eta a k) (hM:Function.Injective ((supportRestrict G).comp (T.maskLin eta))):
    (∀ i:G,partialWordVector T eta G wf wg i≠0)∧
    ∃ b0:Fin 2→K,b0≠0∧∀ i:G,(T.W i.val).mulVec a∈K∙k∨partialWordVector T eta G wf wg i∈K∙b0:=by
  have hL:=two_quotient_I5_q5_rank_le_three h eta a k G hg16 hB hquot wf wg hzero hm hM hl
  have hL3:Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg))=3:=by
    by_contra hn
    exact c.q5_I5_projected_rank_le_two_impossible heta G hI hG hB a s k k ha hs hk h3 hsub hcap wf wg hf hg hzero hV hgen hm hframe hq hIgen hpair hVnz (by omega)
  obtain ⟨hspan,hker⟩:=two_quotient_I5_q5_exact_span h eta a k G hg16 hB hquot wf wg hzero hm hM hl hL3
  have hNZ:=exact_old_moment_kernel_no_inactive T eta k G (by omega) hplane wf wg hframe hker hm
  obtain ⟨l,hl',b0,hb0,hR0⟩:=c.q5_projected_rank_three_two_rulings heta G hB a s k k ha hs hk hsub wf wg hf hg hzero hV hgen hm hCross hL
  have heq:=c.projected_two_ruling_left_special heta G hB a k k l ha hk hl' wf wg hf hg hV hgen hm b0 hb0 hR0
  exact ⟨hNZ,b0,hb0,by simpa only [heq] using hR0⟩

#print axioms RegularResponseRows.q5_I5_projected_rank_le_two_impossible
#print axioms exact_old_moment_kernel_no_inactive
#print axioms RegularResponseRows.q5_I5_rank_three_and_ruling
end M3Atoms
