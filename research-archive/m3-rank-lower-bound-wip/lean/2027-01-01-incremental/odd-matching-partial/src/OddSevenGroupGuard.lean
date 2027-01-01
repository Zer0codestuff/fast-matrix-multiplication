import OddPlaneSevenData
import OddRebaseCover
import OddMixedExtras

/-! Plane-seven direct group guards do not require stationarity of
the relation space. Full physical dual sections or proportional
literal U pairs would force already excluded saturated planes. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

set_option maxHeartbeats 800000 in
theorem plane7_group_section_le_two666 (R:NormalOdd666 K) (I₀:Finset (Fin 21))
    (h7:I₀.card=7) (hB:∀j,oddSetsB j⊆I₀) (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (τ:{i // i∈Finset.univ\I₀}→K) (l:K) (w:V) (hw:w≠0)
    (hLine:∀i∈groupLabels (Finset.univ\I₀) τ l,wRow R.T (basisE 2) i∈K∙w):
    Module.finrank K (alphaSection R.T (Finset.univ\I₀) τ l)≤2:=by
  classical
  let r:V:=basisE 2
  let J:=Finset.univ\I₀
  let G:=groupLabels J τ l
  have hzero:∀i∉J,wRow R.T r i=0:=fun i hi=>hplane i (by simpa [J] using hi)
  have hJc:J.card=14:=by simp [J,Finset.card_sdiff,h7]
  have hdisj:Disjoint G I₀:=Finset.disjoint_left.mpr
    (fun i hi hI=>(Finset.mem_sdiff.mp (groupLabels_subset J τ l hi)).2 hI)
  have hm:=exact_thin_row_capacity R.exact (by simp) r w (oddBasisNZ _) hw (G∪I₀) (by
    intro i hi
    rcases Finset.mem_union.mp hi with hG|hI
    · exact hLine i hG
    · rw [hplane i hI];exact Submodule.zero_mem _)
  rw [Finset.card_union_of_disjoint hdisj,h7] at hm
  obtain ⟨s0,hs0⟩:=M3Pointcap.exists_nonzero_coord (oddBasisNZ (K:=K) 2)
  have hcap:=alphaSection_rank_le_three R.exact r s0 hs0 J hzero (by simp) τ l w hw hLine
  by_contra! hbig
  change 2<Module.finrank K (alphaSection R.T J τ l) at hbig
  have h3:Module.finrank K (alphaSection R.T J τ l)=3:=by omega
  have he:=alphaSection_full_rowbank R.exact r s0 hs0 J hzero (by simp) τ l w hw hLine h3
  let H:=J\G
  have hHc:H.card=J.card-G.card:=by
    change (J\G).card=J.card-G.card
    rw [Finset.card_sdiff_of_subset (groupLabels_subset J τ l)]
  have hHplane:∀i∈H,wRow R.T.rotate w i=0:=by
    intro i hi
    let j:{i // i∈J}:=⟨i,(Finset.mem_sdiff.mp hi).1⟩
    have hh:=alphaSection_companion_plane R.T J τ l w he j
      (fun he'=>(Finset.mem_sdiff.mp hi).2 ((groupLabels_mem_iff J τ l j).mpr he'))
    exact (wRow_eq_zero_iff R.T.rotate w i).mpr hh
  have hker:Module.finrank K (dotLin w).ker=2:=by
    have hh:=nonzeroForm_ker_finrank (dotLin w) (fun hz=>hw (dotLin_injective (by simpa using hz)))
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  have hHup:=exact_plane_capacity8 R.exact (by simp) _ hker H
    (fun i hi=>(wRow_eq_zero_iff R.T.rotate w i).mp (hHplane i hi))
  have hH8:H.card=8:=by rw [hJc] at hHc;omega
  have hHdisj:Disjoint H I₀:=Finset.disjoint_left.mpr
    (fun i hi hiI=>(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2 hiI)
  exact odd_companion_station_impossible666 R.exact I₀ H w hw hH8 hHdisj hHplane
    (fun j=>basisE (oldAxis j)) (fun j=>basisE (oppositeAxis j))
    (fun j=>basisE (oldAxis j)) (fun j=>basisE (oppositeAxis j))
    (fun j=>oddBasisNZ _) (fun j=>oddBasisNZ _) (fun j=>oddBasisNZ _) (fun j=>oddBasisNZ _)
    R.A3 R.B3 (by rw [R.Aeq,R.Aeq];decide) (oddBasisDistinct _ _ (by decide))
    (fun j=>by rw [R.Beq];exact hB j)
    (fun j=>by rw [R.Aeq];exact NormalOdd666.AmeetOldB I₀ hB j) R.AcoverPair

set_option maxHeartbeats 800000 in
theorem plane7_group_Uspan_ge_two666 (R:NormalOdd666 K)
    (hmax:∀T':Tape,T'.BrentExact→atomCount T'≤6)
    (I₀:Finset (Fin 21)) (h7:I₀.card=7) (hB:∀j,oddSetsB j⊆I₀)
    (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (hn:∀i∈Finset.univ\I₀,wRow R.T (basisE 2) i≠0)
    (G:Finset (Fin 21)) (hG:G⊆Finset.univ\I₀) (hG2:2≤G.card)
    (w:V) (hw:w≠0) (hLine:∀i∈G,wRow R.T (basisE 2) i∈K∙w):
    2≤Module.finrank K (activeU R.T G):=by
  classical
  by_contra! hsmall
  obtain ⟨i,hi,j,hj,hij⟩:=Finset.one_lt_card.mp hG2
  have hUnz:=minimal_U_nonzero (exact_minimal21 R.exact (by simp))
  have he:activeU R.T G=K∙R.T.U i:=
    (Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (activeU_mem R.T G i hi)) (by
      rw [finrank_span_singleton (hUnz i)];omega)).symm
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp
    (show R.T.U j∈K∙R.T.U i by rw [←he];exact activeU_mem R.T G j hj)
  have hd0:d≠0:=by intro he';exact hUnz j (by rw [←hd,he',zero_smul])
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp (hLine i hi)
  obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp (hLine j hj)
  have hb0:b≠0:=by intro he';exact hn j (hG hj) (by rw [←hb,he',zero_smul])
  let lam:K:=-a/b
  have hcomb:wRow R.T (basisE 2) i+lam•wRow R.T (basisE 2) j=0:=by
    rw [←ha,←hb,smul_smul,←add_smul]
    have he':a+lam*b=0:=by dsimp [lam];field_simp [hb0] <;> ring
    rw [he',zero_smul]
  obtain ⟨S,H,h8,hB',hpl⟩:=odd_common_U_pair_rebase666 R hmax I₀ h7 hB hplane i j hij
    (Finset.mem_sdiff.mp (hG hi)).2 d lam hd0 hd.symm hcomb
  exact odd_old_axis_W_plane8_impossible666 S H h8 hB' hpl

#print axioms plane7_group_section_le_two666
#print axioms plane7_group_Uspan_ge_two666
end M3Odd222
