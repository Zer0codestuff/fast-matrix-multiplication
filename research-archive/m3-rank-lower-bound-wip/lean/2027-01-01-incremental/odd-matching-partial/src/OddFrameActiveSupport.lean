import OddFrameUniquePair
import OddPhysicalFullPoint
import RectangularCompression
import PlaneSixCompanion730

/-! Exact active support at two nonzero group directions. The singleton
Z cannot be silently ignored: its inactivity violates the fullpoint4
capacity. A literal outside C label lies in an active own group by
fibre-lifting the physical dual alpha word. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace FourRows666

theorem group_own_col_active666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
     (h:T.BrentExact) (a:V) (g:Fin 4)
    (i:Fin 21) (hi:i∈F.group g) (hcol:T.U i∈pointBank a):
    dotProduct (F.w g) a≠0:=by
  classical
  intro hzero
  let J:=Finset.univ\I₀
  let k:{i // i∈J}:=⟨i,groupLabels_subset J D.τ (F.enum g).val hi⟩
  have htag:D.τ k=(F.enum g).val:=(groupLabels_mem_iff J D.τ _ k).mp hi
  have hU:T.U i≠0:=minimal_U_nonzero (exact_minimal21 h (by simp)) i
  have hex:∃p q:Fin 3,T.U i p q≠0:=by
    by_contra! hnot
    apply hU
    ext p q
    exact hnot p q
  obtain ⟨p,q,hpq⟩:=hex
  let A:=Matrix.vecMulVec (Pi.single q (1:K)) (Pi.single p (1:K))
  have hAi:T.alpha A i≠0:=by dsimp [A];rw [alpha_outer_single];exact hpq
  obtain ⟨A',he⟩:=exteriorAlpha_fibre_lift T J D.τ (F.enum g).val
    (fun z hz=>D.relClosed (F.enum g).val z hz) A
  have hA':A'∈alphaSection T J D.τ (F.enum g).val:=by
    change exteriorAlpha T J A'∈fibreSupported D.τ (F.enum g).val
    rw [he]
    exact fibrePart_supported D.τ _ _
  have hc:=congrFun he k
  change T.alpha A' i=fibrePart D.τ (F.enum g).val (exteriorAlpha T J A) k at hc
  simp only [fibrePart,htag,ite_true] at hc
  change T.alpha A' i=T.alpha A i at hc
  rw [F.selSection g] at hA'
  obtain ⟨v,hv,rfl⟩:=Submodule.mem_map.mp hA'
  obtain ⟨w,hw⟩:=pointBank_outer_exists a (T.U i) hcol
  have hdead:T.alpha (Matrix.vecMulVec v (F.w g)) i=0:=by
    rw [M3Twin.alpha_outer_eval,hw,Matrix.vecMulVec_mulVec,dotProduct_smul,hzero,smul_zero]
  exact hAi (hc.symm.trans hdead)

theorem group_all_active666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
     (a:V) (g:Fin 4)
    (hn:∀i∈Finset.univ\I₀,wRow T r i≠0) (ha:dotProduct (F.w g) a≠0):
    F.group g⊆activeSlice T (Matrix.vecMulVec a r):=by
  intro i hi
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (F.rowLine g i hi)
  have hc0:c≠0:=by
    intro he
    apply hn i (groupLabels_subset _ D.τ _ hi)
    rw [←hc,he,zero_smul]
  have hγ:T.gamma (Matrix.vecMulVec a r) i≠0:=by
    rw [gamma_outer_wRow,←hc,smul_dotProduct]
    exact smul_ne_zero hc0 ha
  simpa [activeSlice] using hγ

theorem groups_disjoint666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
     (g h:Fin 4) (hne:g≠h):Disjoint (F.group g) (F.group h):=by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  let j:{i // i∈Finset.univ\I₀}:=⟨i,groupLabels_subset _ D.τ _ hi⟩
  have he1:D.τ j=(F.enum g).val:=(groupLabels_mem_iff _ D.τ _ j).mp hi
  have he2:D.τ j=(F.enum h).val:=(groupLabels_mem_iff _ D.τ _ j).mp hj
  exact hne (F.tags_injective (he1.symm.trans he2))

theorem group_Urank666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
     (g:Fin 4):Module.finrank K (activeU T (F.group g))=2:=by
  have he:=D.group_mass666 (F.enum g).val
  rw [F.groupN,F.groupCard] at he
  change Module.finrank K (activeU T (F.group g))+1=3 at he
  omega

set_option maxHeartbeats 800000 in
theorem active_two_groups_Z666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
     (h:T.BrentExact) (hr:r≠0) (a:V) (ha:a≠0)
    (hplane:∀i∈I₀,wRow T r i=0) (hn:∀i∈Finset.univ\I₀,wRow T r i≠0)
    (hZ:D.Z.card=1) (g k:Fin 4) (hgk:g≠k)
    (hg:dotProduct (F.w g) a≠0) (hk:dotProduct (F.w k) a≠0)
    (hOther:∀j,j≠g→j≠k→dotProduct (F.w j) a=0):
    activeSlice T (Matrix.vecMulVec a r)=F.group g∪F.group k∪D.Z:=by
  classical
  let G:=F.group g∪F.group k
  let L:=activeSlice T (Matrix.vecMulVec a r)
  have hGsub:G⊆L:=Finset.union_subset (F.group_all_active666 a g hn hg) (F.group_all_active666 a k hn hk)
  have hLsub:L⊆G∪D.Z:=by
    intro i hi
    rcases F.support_tags666 a hplane i hi with hz|⟨j,hj,hne⟩
    · exact Finset.mem_union_right _ hz
    · by_cases he:j=g
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (he ▸ hj))
      · have he':j=k:=by by_contra he';exact hne (hOther j he he')
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (he' ▸ hj))
  have hZsub:D.Z⊆L:=by
    by_contra hnZ
    obtain ⟨z,hz,hznot⟩:=Finset.not_subset.mp hnZ
    have hZe:D.Z={z}:=(Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hz) (by rw [hZ];simp)).symm
    have hsub:L⊆G:=by
      intro i hi
      rcases Finset.mem_union.mp (hLsub hi) with hG|hZ'
      · exact hG
      · have he:i=z:=by simpa [hZe] using hZ'
        exact False.elim (hznot (he ▸ hi))
    have hsup:=Submodule.finrank_mono (activeU_union_le730 T (F.group g) (F.group k))
    have hsum:=Submodule.finrank_sup_add_finrank_inf_eq (activeU T (F.group g)) (activeU T (F.group k))
    have hdim:Module.finrank K (activeU T G)≤4:=by
      change Module.finrank K (activeU T G)≤_ at hsup
      rw [F.group_Urank666,F.group_Urank666] at hsum
      omega
    have hpoint:pointBank a≤activeU T G:=(pointBank_le_activeU h a r hr).trans
      (by apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩;exact activeU_mem T G _ (hsub i.property))
    have hcap:=fullpointU_four666 h a ha (activeU T G) hpoint hdim G (fun i hi=>activeU_mem T G i hi)
    have hcard:G.card=6:=by
      have hg3:(F.group g).card=3:=F.groupCard g
      have hk3:(F.group k).card=3:=F.groupCard k
      rw [Finset.card_union_of_disjoint (F.groups_disjoint666 g k hgk),hg3,hk3]
    omega
  exact Finset.Subset.antisymm hLsub (Finset.union_subset hGsub hZsub)

end FourRows666

#print axioms FourRows666.group_own_col_active666
#print axioms FourRows666.group_all_active666
#print axioms FourRows666.groups_disjoint666
#print axioms FourRows666.group_Urank666
#print axioms FourRows666.active_two_groups_Z666
end M3Odd222
