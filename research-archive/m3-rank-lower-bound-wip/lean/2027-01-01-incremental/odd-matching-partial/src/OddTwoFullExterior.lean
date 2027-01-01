import OddStationaryEight
import TwinMatched

/-! Two complete actual opposite stations in an exterior of a saturated
physical plane force a new three-support station with the plane normal.
This is the simplified z2 companion terminal for odd matching [6,6,6]. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace StationaryEightData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:Fin 3→K} {J:Finset (Fin 21)} (D:M3Odd222.StationaryEightData (K:=K) T r J)

noncomputable def tags : Finset K := (fibreValues D.τ).erase D.fresh

noncomputable def group (l:K) : Finset (Fin 21) := groupLabels J D.τ l

noncomputable def n (l:K):Nat:=Module.finrank K (exteriorBeta T r (D.group l)).range

theorem full_opposite_group666 (h:T.BrentExact) (hr:r≠0)
    (q p:Fin 3→K) (hq:q≠0) (hp:p≠0)
    (G:Finset (Fin 21)) (hG:activeSlice T.rotate (Matrix.vecMulVec q p)=G)
    (h3:G.card=3) (hsub:G⊆J):
    ∃l∈D.tags,2≤D.n l∧∀i∈D.group l,wRow T r i∈K∙p:=by
  unfold tags n group
  rw [D.τEq]
  exact fullA_high_group730 h q p r hq hp hr G J D.Z hG h3 hsub D.Zsub
    (fun i hi=>((D.Zexact i).mp hi).2) D.x D.y D.u D.v D.uEq D.vEq D.uNZ D.sep D.fresh D.freshAvoid

/-- The nonzero groups are distinguished by a nonzero row. The rank sum
of four prevents any third positive group after two full stations. -/
theorem two_high_tags666 (hn:∀i∈J,wRow T r i≠0)
    (p p':Fin 3→K) (hDistinct:p∉K∙p')
    (l1 l2:K) (hl1:l1∈D.tags) (hl2:l2∈D.tags)
    (h1:2≤D.n l1) (h2:2≤D.n l2)
    (hW1:∀i∈D.group l1,wRow T r i∈K∙p)
    (hW2:∀i∈D.group l2,wRow T r i∈K∙p'):
    l1≠l2∧D.tags={l1,l2}∧D.Z.card=3:=by
  classical
  have hne:l1≠l2:=by
    intro he
    have hl: l1∈fibreValues D.τ:=Finset.mem_of_mem_erase hl1
    obtain ⟨i,hi⟩:=groupLabels_nonempty_of_tag J D.τ l1 hl
    have hrow:=hn i (groupLabels_subset J D.τ l1 hi)
    apply hDistinct
    exact common_nonzero_line _ p p' hrow (hW1 i hi) (hW2 i (he ▸ hi))
  have hs:∑l∈D.tags,D.n l=4:=D.sumRank
  have hl2':l2∈D.tags.erase l1:=Finset.mem_erase.mpr ⟨hne.symm,hl2⟩
  have he1:=Finset.sum_erase_add D.tags D.n hl1
  have he2:=Finset.sum_erase_add (D.tags.erase l1) D.n hl2'
  rw [hs] at he1
  have hz:∑l∈(D.tags.erase l1).erase l2,D.n l=0:=by omega
  have htags:D.tags={l1,l2}:=by
    ext l
    constructor
    · intro hl
      by_cases h:l=l1
      · simp [h]
      · by_cases h':l=l2
        · simp [h']
        · have hl':l∈(D.tags.erase l1).erase l2:=Finset.mem_erase.mpr ⟨h',Finset.mem_erase.mpr ⟨h,hl⟩⟩
          have hLo:=D.groupRankPositive l hl
          have he:D.n l≤∑j∈(D.tags.erase l1).erase l2,D.n j:=
            Finset.single_le_sum (fun _ _=>Nat.zero_le _) hl'
          rw [hz] at he
          change 1≤D.n l at hLo
          omega
    · intro hl
      rcases Finset.mem_insert.mp hl with he|he
      · exact he.symm ▸ hl1
      · have he':l=l2:=Finset.mem_singleton.mp he
        exact he'.symm ▸ hl2
  have hm:(D.group l1).card≤5 := D.groupCardCap l1 hl1
  have hm':(D.group l2).card≤5 := D.groupCardCap l2 hl2
  have hsum:(∑l∈D.tags,(D.group l).card)+D.Z.card=13:=D.sumCard
  rw [htags,Finset.sum_insert (by simpa using hne),Finset.sum_singleton] at hsum
  have hzcap:=D.Zcard
  exact ⟨hne,htags,by omega⟩

end StationaryEightData

set_option maxHeartbeats 800000 in
theorem two_full_exterior_extract666
    {T:Tape} (h:T.BrentExact) (r:(Fin 3→K)) (hr:r≠0)
    (I₀:Finset (Fin 21)) (h8:I₀.card=8)
    (hplane:∀i∈I₀,wRow T r i=0)
    (hn:∀i∈Finset.univ\I₀,wRow T r i≠0)
    (q p q' p':Fin 3→K) (hq:q≠0) (hp:p≠0) (hq':q'≠0) (hp':p'≠0)
    (hDistinct:p∉K∙p')
    (h3:(activeSlice T.rotate (Matrix.vecMulVec q p)).card=3)
    (h3':(activeSlice T.rotate (Matrix.vecMulVec q' p')).card=3)
    (hF:activeSlice T.rotate (Matrix.vecMulVec q p)⊆Finset.univ\I₀)
    (hF':activeSlice T.rotate (Matrix.vecMulVec q' p')⊆Finset.univ\I₀):
    ∃a:(Fin 3→K),a≠0∧(activeSlice T (Matrix.vecMulVec a r)).card=3:=by
  classical
  let J:=Finset.univ\I₀
  obtain ⟨D⟩:=stationary_eight_data666 h r hr I₀ h8 hplane hn
  obtain ⟨l1,hl1,h1,hW1⟩:=D.full_opposite_group666 h hr q p hq hp _ rfl h3 hF
  obtain ⟨l2,hl2,h2,hW2⟩:=D.full_opposite_group666 h hr q' p' hq' hp' _ rfl h3' hF'
  obtain ⟨hne,htags,hz⟩:=D.two_high_tags666 hn p p' hDistinct l1 l2 hl1 hl2 h1 h2 hW1 hW2
  obtain ⟨a,ha,ha1,ha2⟩:=two_rows_common_nonzero730 p p'
  have hs:activeSlice T (Matrix.vecMulVec a r)⊆D.Z:=by
    intro i hi
    by_contra hnot
    have hγ:T.gamma (Matrix.vecMulVec a r) i≠0:=by simpa [activeSlice] using hi
    apply hγ
    by_cases hj:i∈J
    · let k:{i // i∈J}:=⟨i,hj⟩
      have hne':D.τ k≠D.fresh:=fun he=>hnot (D.Ztag ▸ (groupLabels_mem_iff J D.τ D.fresh k).mpr he)
      have htag:D.τ k∈D.tags:=Finset.mem_erase.mpr
        ⟨hne',Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩
      rw [htags] at htag
      rcases Finset.mem_insert.mp htag with hh|hh
      · have hm:=hW1 i ((groupLabels_mem_iff J D.τ l1 k).mpr hh)
        obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
        rw [gamma_outer_wRow,←hc,smul_dotProduct,ha1,smul_zero]
      · have hm:=hW2 i ((groupLabels_mem_iff J D.τ l2 k).mpr (Finset.mem_singleton.mp hh))
        obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
        rw [gamma_outer_wRow,←hc,smul_dotProduct,ha2,smul_zero]
    · have hzero:wRow T r i=0:=hplane i (by simpa [J] using hj)
      rw [gamma_outer_wRow,hzero,zero_dotProduct]
  have hcap:=Finset.card_le_card hs
  have hlo:=rankOne_support_mass h a r ha hr
  rw [hz] at hcap
  rw [Fintype.card_fin] at hlo
  exact ⟨a,ha,le_antisymm hcap hlo⟩

#print axioms StationaryEightData.full_opposite_group666
#print axioms StationaryEightData.two_high_tags666
#print axioms two_full_exterior_extract666
end M3Odd222
