import OddGrowthOffComplement
import OddSevenTripleDelete
import FullPointSixCapacity

/-! Ordinary physical rows of distinct selected groups are independent
in pairs. The complementary block count leaves only two or three
selected groups, all of projected rank one. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin M3Integration
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace OddGrowthOffGroups
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:Fin 3→K} {J:Finset (Fin 21)} {D:OddPlaneSevenData T r J}
variable {F:GrowthFlag (probeCode T r J D.x) (exteriorRelations T J) (fun i=>D.v i/D.u i)}
variable (E:OddGrowthOffGroups D F)

theorem group_nonempty (l:K) (hl:l∈E.Q):(E.group l).Nonempty:=
  groupLabels_nonempty_of_tag J E.τ l (Finset.mem_of_mem_erase (E.Qsub hl))

theorem group_out_complement (l:K) (hl:l∈E.Q) (i:Fin 21) (hi:i∈E.group l):i∉E.complement:=by
  intro hiM
  let j:{i // i∈J}:=⟨i,groupLabels_subset J E.τ l hi⟩
  have ht:E.τ j=l:=(groupLabels_mem_iff J E.τ l j).mp hi
  have hχ:E.χ j=l:=(E.tag_exact l hl j).mpr ht
  have hf:E.χ j=E.fresh:=(groupLabels_mem_iff J E.χ E.fresh j).mp hiM
  exact E.fresh_not_Q (hχ.symm.trans hf ▸ hl)

theorem distinct_group_labels (l k:K) (hne:l≠k) (i j:Fin 21)
    (hi:i∈E.group l) (hj:j∈E.group k):i≠j:=by
  intro he
  subst j
  let ii:{i // i∈J}:=⟨i,groupLabels_subset J E.τ l hi⟩
  have h1:E.τ ii=l:=(groupLabels_mem_iff J E.τ l ii).mp hi
  have h2:E.τ ii=k:=(groupLabels_mem_iff J E.τ k ii).mp hj
  exact hne (h1.symm.trans h2)

theorem group_rows_independent666 (l k:K) (hl:l∈E.Q) (hk:k∈E.Q) (hne:l≠k)
    (i j:Fin 21) (hi:i∈E.group l) (hj:j∈E.group k)
    (hn:∀i∈J,wRow T r i≠0):
    LinearIndependent K (![wRow T r i,wRow T r j]:Fin 2→V):=by
  classical
  let ii:{i // i∈J}:=⟨i,groupLabels_subset J E.τ l hi⟩
  let jj:{i // i∈J}:=⟨j,groupLabels_subset J E.τ k hj⟩
  have hiTag:E.τ ii=l:=(groupLabels_mem_iff J E.τ l ii).mp hi
  have hjTag:E.τ jj=k:=(groupLabels_mem_iff J E.τ k jj).mp hj
  have hiZ:i∉D.Z:=by
    intro hz
    have hh:E.τ ii=E.fresh:=by rw [E.τEq];simp [markOld,ii,hz]
    exact E.fresh_not_Q (hiTag.symm.trans hh ▸ hl)
  have hjZ:j∉D.Z:=by
    intro hz
    have hh:E.τ jj=E.fresh:=by rw [E.τEq];simp [markOld,jj,hz]
    exact E.fresh_not_Q (hjTag.symm.trans hh ▸ hk)
  apply linearIndependent_fin2.mpr
  refine ⟨by simpa using hn j jj.property,fun c hc=>?_⟩
  change c•wRow T r j=wRow T r i at hc
  have hu:D.u ii=c*D.u jj:=by rw [D.uEq,D.uEq,gamma_outer_wRow,gamma_outer_wRow,←hc,smul_dotProduct];rfl
  have hv:D.v ii=c*D.v jj:=by rw [D.vEq,D.vEq,gamma_outer_wRow,gamma_outer_wRow,←hc,smul_dotProduct];rfl
  have hc0:c≠0:=by intro he;exact D.uNZ ii (by rw [hu,he,zero_mul])
  have ht:D.v ii/D.u ii=D.v jj/D.u jj:=by rw [hu,hv];field_simp [hc0,D.uNZ jj]
  have hτ:E.τ ii=E.τ jj:=by rw [E.τEq];simp [markOld,show ii.val∉D.Z from hiZ,show jj.val∉D.Z from hjZ,ht]
  exact hne (hiTag.symm.trans (hτ.trans hjTag))

theorem group_same_line (l:K) (hl:l∈E.Q) (i j:Fin 21)
    (hi:i∈E.group l) (hj:j∈E.group l) (hn:∀i∈J,wRow T r i≠0):
    wRow T r i∈K∙wRow T r j:=by
  obtain ⟨w,hw,hLine⟩:=E.groupLine l hl
  have hprop:w∈K∙wRow T r j:=common_nonzero_line _ _ _ (hn j (groupLabels_subset J E.τ l hj)) (hLine j hj) (Submodule.mem_span_singleton_self _)
  exact (show K∙w≤K∙wRow T r j from (Submodule.span_singleton_le_iff_mem _ _).mpr hprop) (hLine i hi)

theorem complement_cases (h:T.BrentExact) (hr:r≠0) (hJ:J.card=14):
    (E.Q.card=2∧E.k=2∧E.complement.card=8∧Module.finrank K (exteriorBeta T r E.complement).range=2)∨
    (E.Q.card=3∧E.k=3∧E.complement.card=5∧Module.finrank K (exteriorBeta T r E.complement).range=1):=by
  have hc:=E.complement_card hJ
  obtain ⟨hQ,hQk,hk⟩:=E.k_bounds
  have hb:=E.complement_beta_rank
  let N:=rowOnlyBank (K∙r)⊔activeV T E.complement
  have hN:=exterior_beta_rank_rowbank T r hr E.complement
  change Module.finrank K N=Fintype.card (Fin 3)+_ at hN
  rw [Fintype.card_fin] at hN
  have hsub:rowOnlyBank (K∙r)≤N:=le_sup_left
  have hmem:∀i∈E.complement,T.V i∈N:=fun i hi=>(show activeV T E.complement≤N from le_sup_right) (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
  have hk2:2≤E.k:=by
    by_contra! hsmall
    have hN6 : Module.finrank K ↥N ≤ 6 := by omega
    have hcap:=exact_fullrow_six_capacity T h (by simp) r hr N hsub hN6 E.complement hmem
    omega
  by_cases hk':E.k=2
  · have hcap:=exact_fullrow_five_capacity h (by simp) r hr N hsub (by omega) E.complement hmem
    exact Or.inl ⟨by omega,hk',by omega,by omega⟩
  · have hk3:E.k=3:=by omega
    have hcap:=exact_fullrow_four_capacity h (by simp) r hr N hsub (by omega) E.complement hmem
    exact Or.inr ⟨by omega,hk3,by omega,by omega⟩

end OddGrowthOffGroups

#print axioms OddGrowthOffGroups.group_rows_independent666
#print axioms OddGrowthOffGroups.group_same_line
#print axioms OddGrowthOffGroups.complement_cases
end M3Odd222
