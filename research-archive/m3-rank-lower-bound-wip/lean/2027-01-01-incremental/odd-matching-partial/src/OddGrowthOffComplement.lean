import OddGrowthOffGroups

/-! Split precisely the individually closed off-plane groups. No
projection on an active nonstationary group is asserted. The remaining
literal coordinate block has projected beta rank 4-k and relation
rank 5-k, where k is the sum of ranks of the selected groups. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace OddGrowthOffGroups
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:Fin 3→K} {J:Finset (Fin 21)} {D:OddPlaneSevenData T r J}
variable {F:GrowthFlag (probeCode T r J D.x) (exteriorRelations T J) (fun i=>D.v i/D.u i)}
variable (E:OddGrowthOffGroups D F)

noncomputable def χ:{i // i∈J}→K:=selectedTag666 E.τ E.Q E.fresh
noncomputable def complement:Finset (Fin 21):=groupLabels J E.χ E.fresh
noncomputable def group (l:K):Finset (Fin 21):=groupLabels J E.τ l
noncomputable def n (l:K):Nat:=Module.finrank K (exteriorBeta T r (E.group l)).range
noncomputable def k:Nat:=∑l∈E.Q,E.n l

theorem fresh_not_Q:E.fresh∉E.Q:=fun h=> (Finset.mem_erase.mp (E.Qsub h)).1 rfl

theorem tag_exact (l:K) (hl:l∈E.Q) (i:{i // i∈J}):E.χ i=l↔E.τ i=l:=
  selectedTag_exact666 E.τ E.Q E.fresh E.fresh_not_Q l hl i

theorem group_exact (l:K) (hl:l∈E.Q):groupLabels J E.χ l=E.group l:=by
  ext i
  constructor
  · intro hi
    let j:{i // i∈J}:=⟨i,groupLabels_subset J E.χ l hi⟩
    exact (groupLabels_mem_iff J E.τ l j).mpr ((E.tag_exact l hl j).mp ((groupLabels_mem_iff J E.χ l j).mp hi))
  · intro hi
    let j:{i // i∈J}:=⟨i,groupLabels_subset J E.τ l hi⟩
    exact (groupLabels_mem_iff J E.χ l j).mpr ((E.tag_exact l hl j).mpr ((groupLabels_mem_iff J E.τ l j).mp hi))

theorem fibre_exact (l:K) (hl:l∈E.Q):fibreSupported E.χ l=fibreSupported E.τ l:=by
  ext v
  constructor
  · intro hv i hi
    exact hv i (fun h=>hi ((E.tag_exact l hl i).mp h))
  · intro hv i hi
    exact hv i (fun h=>hi ((E.tag_exact l hl i).mpr h))

theorem χ_closed_R:∀l v,v∈exteriorRelations T J→fibreLin E.χ l v∈exteriorRelations T J:=
  selectedTag_closed666 E.τ E.Q E.fresh E.fresh_not_Q _ (fun l hl v hv=>D.S_le_R (F.G_le (E.closedR l hl v hv)))

theorem χ_closed_S:∀l v,v∈probeCode T r J D.x→fibreLin E.χ l v∈probeCode T r J D.x:=
  selectedTag_closed666 E.τ E.Q E.fresh E.fresh_not_Q _ (fun l hl v hv=>F.G_le (E.closedR l hl v (D.S_le_R hv)))

theorem seed_complement_nonzero :
    ∃i:{i // i∈J},E.χ i=E.fresh∧F.seed i≠0:=by
  classical
  have hRd:Module.finrank K (exteriorRelations T J)=Module.finrank K (probeCode T r J D.x)+1:=by rw [D.Rdim,D.Sdim]
  have hpos:F.activeValues.Nonempty:=Finset.card_pos.mp (by have :=F.active_count_lower hRd;omega)
  obtain ⟨l,hl⟩:=hpos
  have hn:flagFibre (fun i=>D.v i/D.u i) F.seed l≠0:=fun he=>(Finset.mem_filter.mp hl).2 (he.symm ▸ Submodule.zero_mem _)
  have he:∃i,flagFibre (fun i=>D.v i/D.u i) F.seed l i≠0:=by
    by_contra! h
    exact hn (funext h)
  obtain ⟨i,hi⟩:=he
  have ht:D.v i/D.u i=l:=by
    by_contra hn'
    exact hi (by simp [flagFibre,fiberSet,Set.indicator_apply,hn'])
  have hsi:F.seed i≠0:=by
    intro hz;exact hi (by simp [flagFibre,fiberSet,Set.indicator_apply,hz])
  have hiZ:i.val∉D.Z:=fun hz=>hsi (D.probe_zero_on_Z666 i.val hz F.seed F.seed_mem)
  have hτ:E.τ i=l:=by rw [E.τEq];simp [markOld,hiZ,ht]
  have hQ:E.τ i∉E.Q:=fun h=>E.Qinactive _ h (hτ.symm ▸ hl)
  exact ⟨i,(selectedTag_fresh666 E.τ E.Q E.fresh E.fresh_not_Q i).mpr hQ,hsi⟩

theorem χ_values : M3PlaneFilter.fibreValues E.χ=insert E.fresh E.Q:=by
  classical
  ext l
  constructor
  · intro hl
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hl
    by_cases h:E.τ i∈E.Q
    · have he:E.τ i=l:=by simpa [χ,selectedTag666,h] using hi
      exact Finset.mem_insert_of_mem (he ▸ h)
    · have he:E.fresh=l:=by simpa [χ,selectedTag666,h] using hi
      exact Finset.mem_insert.mpr (Or.inl he.symm)
  · intro hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · obtain ⟨i,hi,_⟩:=E.seed_complement_nonzero
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
    · obtain ⟨i,_,hi⟩:=Finset.mem_image.mp (Finset.mem_of_mem_erase (E.Qsub hl))
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(E.tag_exact l hl i).mpr hi⟩

theorem complement_Z:D.Z⊆E.complement:=by
  intro i hi
  let j:{i // i∈J}:=⟨i,D.Zsub hi⟩
  have ht:E.τ j=E.fresh:=(groupLabels_mem_iff J E.τ E.fresh j).mp (E.Ztag.symm ▸ hi)
  exact (groupLabels_mem_iff J E.χ E.fresh j).mpr ((selectedTag_fresh666 E.τ E.Q E.fresh E.fresh_not_Q j).mpr (by rw [ht];exact E.fresh_not_Q))

theorem complement_card (hJ:J.card=14):E.complement.card+E.k+2*E.Q.card=14:=by
  have hsum:=sum_group_label_card J E.χ
  rw [E.χ_values,Finset.sum_insert E.fresh_not_Q,hJ] at hsum
  have he:(∑l∈E.Q,(groupLabels J E.χ l).card)=E.k+2*E.Q.card:=by
    calc
      _=∑l∈E.Q,(E.n l+2):=Finset.sum_congr rfl (fun l hl=>by rw [E.group_exact l hl];exact E.groupMass l hl)
      _=_:=by simp [k,Finset.sum_add_distrib,mul_comm]
  rw [he] at hsum
  change E.complement.card+(E.k+2*E.Q.card)=14 at hsum
  omega

theorem complement_S_rank:
    Module.finrank K ↥(probeCode T r J D.x⊓fibreSupported E.χ E.fresh)+E.k=4:=by
  let S:=probeCode T r J D.x
  have he:=fibreSplit_finrank S E.χ E.χ_closed_S
  have ht : (∑l∈M3PlaneFilter.fibreValues E.χ,Module.finrank K ↥(S⊓fibreSupported E.χ l)) =
      Module.finrank K ↥S :=
    (Finset.sum_subtype (M3PlaneFilter.fibreValues E.χ) (fun _=>Iff.rfl) _).trans he.symm
  rw [E.χ_values,Finset.sum_insert E.fresh_not_Q] at ht
  have hh:(∑l∈E.Q,Module.finrank K ↥(S⊓fibreSupported E.χ l))=E.k:=
    Finset.sum_congr rfl (fun l hl=>by rw [E.fibre_exact l hl];exact E.groupRankExactS l hl)
  rw [hh] at ht
  change _ = Module.finrank K (probeCode T r J D.x) at ht
  rw [D.Sdim] at ht
  exact ht

theorem complement_R_rank:
    Module.finrank K ↥(exteriorRelations T J⊓fibreSupported E.χ E.fresh)+E.k=5:=by
  let S:=exteriorRelations T J
  have he:=fibreSplit_finrank S E.χ E.χ_closed_R
  have ht : (∑l∈M3PlaneFilter.fibreValues E.χ,Module.finrank K ↥(S⊓fibreSupported E.χ l)) =
      Module.finrank K ↥S :=
    (Finset.sum_subtype (M3PlaneFilter.fibreValues E.χ) (fun _=>Iff.rfl) _).trans he.symm
  rw [E.χ_values,Finset.sum_insert E.fresh_not_Q] at ht
  have hh:(∑l∈E.Q,Module.finrank K ↥(S⊓fibreSupported E.χ l))=E.k:=
    Finset.sum_congr rfl (fun l hl=>by rw [E.fibre_exact l hl];exact E.groupRankExact l hl)
  rw [hh] at ht
  change _ = Module.finrank K (exteriorRelations T J) at ht
  rw [D.Rdim] at ht
  exact ht

theorem k_bounds:1≤E.Q.card∧E.Q.card≤E.k∧E.k≤3:=by
  have hp:=Finset.card_pos.mpr E.Qpos
  have hsum:∑l∈E.Q,1≤∑l∈E.Q,E.n l:=Finset.sum_le_sum E.groupRankPositive
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hsum
  change E.Q.card≤E.k at hsum
  obtain ⟨i,hi,hseed⟩:=E.seed_complement_nonzero
  let v:=fibreLin E.χ E.fresh F.seed
  have hv:v∈probeCode T r J D.x⊓fibreSupported E.χ E.fresh:=
    ⟨E.χ_closed_S _ _ F.seed_mem,fibrePart_supported E.χ _ _⟩
  have hv0:v≠0:=by
    intro he
    have hh:=congrFun he i
    exact hseed (by simpa [v,fibreLin,fibrePart,hi] using hh)
  have hd:=Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
  rw [finrank_span_singleton hv0] at hd
  have hr:=E.complement_S_rank
  exact ⟨hp,hsum,by omega⟩

theorem complement_beta_rank:
    Module.finrank K (exteriorBeta T r E.complement).range+E.k=4:=by
  have he:=E.complement_S_rank
  rw [probe_fibre_finrank666 T r D.x J (fun i hi=>by rw [←D.uEq ⟨i,hi⟩];exact D.uNZ _)
    E.χ E.fresh (fun v hv=>E.χ_closed_S _ _ hv)] at he
  exact he

theorem complement_U_rank:
    Module.finrank K (activeU T E.complement)+(5-E.k)=E.complement.card:=by
  have hU:=map_fibre_rank (bankMap (K:=K) (fun i:{i // i∈J}=>T.U i)) E.χ E.fresh
  change Module.finrank K ((fibreSupported E.χ E.fresh).map (bankMap _))+
    Module.finrank K ↥(exteriorRelations T J⊓fibreSupported E.χ E.fresh)=Nat.card {j // E.χ j=E.fresh} at hU
  rw [fibre_U_image,←groupLabels_card J E.χ E.fresh] at hU
  have hR:=E.complement_R_rank
  change Module.finrank K (activeU T E.complement)+_ = E.complement.card at hU
  omega

end OddGrowthOffGroups

#print axioms OddGrowthOffGroups.complement_card
#print axioms OddGrowthOffGroups.k_bounds
#print axioms OddGrowthOffGroups.complement_beta_rank
#print axioms OddGrowthOffGroups.complement_U_rank
end M3Odd222
