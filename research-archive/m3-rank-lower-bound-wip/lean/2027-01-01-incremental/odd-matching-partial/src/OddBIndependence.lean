import OddCommonOutsideRow

/-! The two old B stations form a six-dimensional literal W bank;
one exterior W label extends it to an independent seven-set. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

set_option maxHeartbeats 800000 in
theorem oldB_with_exterior_W_independent666 (R:NormalOdd666 K) (I₀:Finset (Fin 21))
    (hB:∀j,oddSetsB j⊆I₀) (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (z:Fin 21) (hz:wRow R.T (basisE 2) z≠0):
    LinearIndependent K (fun i:{i // i∈insert z oddBunion}=>R.T.W i.val):=by
  classical
  let T:=R.T.rotate.rotate
  let L:=activeU T oddBunion
  let H:=activeU T (insert z oddBunion)
  have hp (j:Fin 2):pointBank (Q:=Fin 3) (basisE (oldAxis j):V)≤L:=by
    have hh:=rankOne_support3_bank R.exact.rotate.rotate (basisE (oldAxis j)) (basisE (oppositeAxis j))
      (oddBasisNZ _) (oddBasisNZ _) (by simp) (R.B3 j)
    rw [R.Beq] at hh
    rw [←hh]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact activeU_mem T oddBunion i (by fin_cases j <;> first | exact Finset.mem_union_left _ i.property | exact Finset.mem_union_right _ i.property)
  have hn:K∙(basisE 0:V)≠K∙basisE 1:=by
    intro he
    exact oddBasisDistinct (K:=K) 0 1 (by decide) (by rw [←he]; exact Submodule.mem_span_singleton_self _)
  have hd:=pointBank_disjoint_of_distinct (Q:=Fin 3) (basisE 0:V) (basisE 1) (oddBasisNZ _) (oddBasisNZ _) hn
  have hs:=Submodule.finrank_sup_add_finrank_inf_eq (pointBank (Q:=Fin 3) (basisE 0:V)) (pointBank (Q:=Fin 3) (basisE 1:V))
  rw [hd.eq_bot,finrank_bot,pointBank_finrank _ (oddBasisNZ _),pointBank_finrank _ (oddBasisNZ _),Fintype.card_fin] at hs
  have hlo:=Submodule.finrank_mono (sup_le (hp 0) (hp 1))
  change Module.finrank K ↥((pointBank (Q:=Fin 3) (basisE 0:V)⊔pointBank (Q:=Fin 3) (basisE 1:V)):Submodule K M)≤Module.finrank K L at hlo
  have hL6:6≤Module.finrank K L:=by omega
  have hLplane:L≤columnBank (dotLin (basisE 2:V)).ker:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (wRow_eq_zero_iff R.T (basisE 2) i).mp (hplane i (oddBunion_subset666 I₀ hB i.property))
  have hZnot:R.T.W z∉L:=fun he=>hz ((wRow_eq_zero_iff R.T (basisE 2) z).mpr (hLplane he))
  have hZout:z∉oddBunion:=fun he=>hz (hplane z (oddBunion_subset666 I₀ hB he))
  have hLH:L≤H:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact activeU_mem T _ i (Finset.mem_insert_of_mem i.property)
  have hlt:L<H:=lt_of_le_of_ne hLH (fun he=>hZnot (he.symm ▸ activeU_mem T (insert z oddBunion) z (Finset.mem_insert_self _ _)))
  have hH7:=Submodule.finrank_lt_finrank_of_lt hlt
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card {i // i∈insert z oddBunion}≤Module.finrank K H
  rw [Fintype.card_coe,Finset.card_insert_of_notMem hZout,oddBunion_card666]
  omega

theorem oldB_exterior_subset_W_independent666 (R:NormalOdd666 K) (I₀:Finset (Fin 21))
    (hB:∀j,oddSetsB j⊆I₀) (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (z:Fin 21) (hz:wRow R.T (basisE 2) z≠0)
    (G:Finset (Fin 21)) (hG:G⊆insert z oddBunion):
    LinearIndependent K (fun i:{i // i∈G}=>R.T.W i.val):=by
  let e:{i // i∈G}→{i // i∈insert z oddBunion}:=fun i=>⟨i.val,hG i.property⟩
  have hEinj:Function.Injective e:=fun i j he=>Subtype.ext (congrArg (fun x:{i // i∈insert z oddBunion}=>x.val) he)
  exact (oldB_with_exterior_W_independent666 R I₀ hB hplane z hz).comp e hEinj

#print axioms oldB_with_exterior_W_independent666
#print axioms oldB_exterior_subset_W_independent666
end M3Odd222
