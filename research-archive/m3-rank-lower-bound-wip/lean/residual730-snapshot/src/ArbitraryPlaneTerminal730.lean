import ArbitraryPlaneHigh730
import ExactPlaneSeven
/-! An arbitrary saturated W plane with one full exterior A and one
interior label of another A. Given its proved stationary group
decomposition, the exact count forces a new actual C with this row. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem two_rows_common_nonzero730 (w v:(Fin 3→K)):∃x:(Fin 3→K),x≠0∧dotProduct w x=0∧dotProduct v x=0:=by
  let f:(Fin 3→K)→ₗ[K] (K×K):=(dotLin w).prod (dotLin v)
  have he:=LinearMap.finrank_range_add_finrank_ker f
  have hh:Module.finrank K f.range≤2:=by
    have hh:=Submodule.finrank_le f.range
    simpa [Module.finrank_prod,Module.finrank_self] using hh
  have hn:Module.finrank K f.ker≥1:=by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at he
    omega
  have hb:f.ker≠⊥:=by
    intro hh;rw [hh,finrank_bot] at hn;omega
  have hex:∃x∈f.ker,x≠0:=by
    by_contra! hn
    apply hb
    apply le_antisymm _ bot_le
    intro x hx
    exact hn x hx
  obtain ⟨x,hx,hnx⟩:=hex
  have hz:=LinearMap.mem_ker.mp hx
  exact ⟨x,hnx,congrArg Prod.fst hz,congrArg Prod.snd hz⟩

theorem arbitrary_plane_stationary_terminal730
    {T:Tape730 (K:=K)} (h:T.BrentExact) (r:(Fin 3→K)) (hr:r≠0)
    (I₀ J Z:Finset (Fin 21)) (hJ:J=Finset.univ\I₀) (hJc:J.card=13)
    (hplane:∀i∈I₀,wRow T r i=0) (hZ:Z⊆J)
    (τ:{i // i∈J}→K) (fresh:K) (hZeq:groupLabels J τ fresh=Z)
    (u:{i // i∈J}→K) (hu:∀i,u i≠0)
    (hD:(exteriorBeta T r J).range.map (diagLin u)=exteriorRelations T J)
    (hDcl:∀l z,z∈(exteriorBeta T r J).range→fibreLin τ l z∈(exteriorBeta T r J).range)
    (hRcl:∀l z,z∈exteriorRelations T J→fibreLin τ l z∈exteriorRelations T J)
    (l0:K) (hl0:l0∈(fibreValues τ).erase fresh)
    (p q p' q':(Fin 3→K)) (hp:p≠0) (hq:q≠0) (hp':p'≠0) (hq':q'≠0)
    (hA:(activeSlice T.rotate (Matrix.vecMulVec q p)).card=3)
    (hA':(activeSlice T.rotate (Matrix.vecMulVec q' p')).card=3)
    (hdisj:Disjoint (activeSlice T.rotate (Matrix.vecMulVec q p)) (activeSlice T.rotate (Matrix.vecMulVec q' p')))
    (i:Fin 21) (hi:i∈I₀) (hiA:i∈activeSlice T.rotate (Matrix.vecMulVec q' p'))
    (hLine:∀l∈(fibreValues τ).erase fresh,∃w:(Fin 3→K),w≠0∧∀i∈groupLabels J τ l,wRow T r i∈K∙w)
    (hLine0:∀i∈groupLabels J τ l0,wRow T r i∈K∙p)
    (hcount:(Z.card=2∧Module.finrank K (exteriorBeta T r (groupLabels J τ l0)).range=2∧
        (groupLabels J τ l0).card=5)∨
      (Z.card=3∧((fibreValues τ).erase fresh).card=2)):
    ∃a:(Fin 3→K),a≠0∧(activeSlice T (Matrix.vecMulVec a r)).card=3:=by
  classical
  have hzero:∀i∉J,wRow T r i=0:=by
    intro i hi
    apply hplane
    by_contra hn
    exact hi (by simp [hJ,hn])
  rcases hcount with ⟨hz,hn,hm⟩|⟨hz,hcard⟩
  · have hmass:=stationary_group_mass T r J u τ l0 hu hD (fun z hz=>hDcl l0 z hz)
    have hd:Module.finrank K (activeU T (groupLabels J τ l0))=3:=by rw [hn,hm] at hmass;omega
    have hsec:Module.finrank K (alphaSection T J τ l0)=3:=by
      rw [alphaSection_rank h r hr J hzero τ l0 (fun z hz=>hRcl l0 z hz),hd]
    obtain ⟨s0,hs0⟩:=M3Pointcap.exists_nonzero_coord hr
    have hfull:=alphaSection_full_rowbank h r s0 hs0 J hzero (by simp) τ l0 p hp hLine0 hsec
    let H:=J\groupLabels J τ l0
    have hH:H.card=8:=by rw [Finset.card_sdiff_of_subset (groupLabels_subset J τ l0),hJc,hm]
    have hplane':∀j∈H,wRow T.rotate p j=0:=by
      intro j hj
      let k:{i // i∈J}:=⟨j,(Finset.mem_sdiff.mp hj).1⟩
      have hh:=alphaSection_companion_plane T J τ l0 p hfull k
        (fun he=>(Finset.mem_sdiff.mp hj).2 ((groupLabels_mem_iff J τ l0 k).mpr he))
      exact (wRow_eq_zero_iff T.rotate p j).mpr hh
    have hc:=exact_saturated_plane8_no_cross h.rotate (by simp) q q' p p' hq hq' hp hp' hA hA' hdisj H hH hplane' hiA
    have hiJ:i∈J:= (Finset.mem_sdiff.mp hc).1
    rw [hJ] at hiJ
    exact False.elim ((Finset.mem_sdiff.mp hiJ).2 hi)
  · obtain ⟨l1,l2,hne,he⟩:=Finset.card_eq_two.mp hcard
    have h1:l1∈(fibreValues τ).erase fresh:=by rw [he];simp
    have h2:l2∈(fibreValues τ).erase fresh:=by rw [he];simp
    obtain ⟨w1,hw1,hW1⟩:=hLine l1 h1
    obtain ⟨w2,hw2,hW2⟩:=hLine l2 h2
    obtain ⟨a,ha,ha1,ha2⟩:=two_rows_common_nonzero730 w1 w2
    have hs:activeSlice T (Matrix.vecMulVec a r)⊆Z:=by
      intro i hi
      by_contra hnot
      have hγ:T.gamma (Matrix.vecMulVec a r) i≠0:=by simpa [activeSlice] using hi
      apply hγ
      by_cases hj:i∈J
      · let k:{i // i∈J}:=⟨i,hj⟩
        have hne':τ k≠fresh:=fun he=>hnot (hZeq ▸ (groupLabels_mem_iff J τ fresh k).mpr he)
        have htag:τ k∈(fibreValues τ).erase fresh:=Finset.mem_erase.mpr
          ⟨hne',Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩
        rw [he] at htag
        rcases Finset.mem_insert.mp htag with hh|hh
        · have hm:=hW1 i ((groupLabels_mem_iff J τ l1 k).mpr hh)
          obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
          rw [gamma_outer_wRow,←hc,smul_dotProduct,ha1,smul_zero]
        · have hm:=hW2 i ((groupLabels_mem_iff J τ l2 k).mpr (Finset.mem_singleton.mp hh))
          obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
          rw [gamma_outer_wRow,←hc,smul_dotProduct,ha2,smul_zero]
      · rw [gamma_outer_wRow,hzero i hj,zero_dotProduct]
    have hcap:=Finset.card_le_card hs
    have hlo:=rankOne_support_mass h a r ha hr
    rw [hz] at hcap
    rw [Fintype.card_fin] at hlo
    exact ⟨a,ha,le_antisymm hcap hlo⟩

#print axioms two_rows_common_nonzero730
#print axioms arbitrary_plane_stationary_terminal730
end M3Low223
