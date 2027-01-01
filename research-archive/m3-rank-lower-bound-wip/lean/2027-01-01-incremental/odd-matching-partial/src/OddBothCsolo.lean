import OddBIndependence

/-! Both C-solo extras in the old-axis plane: the zero-class is not
an old A label; its literal isolated rank-one selector annihilates
all but the independent old-B bank and the new zero-class label. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem both_Csolo_Z_not_oldA666 (R:NormalOdd666 K) (I₀:Finset (Fin 21))
    (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0) (hn:∀i∈Finset.univ\I₀,wRow R.T (basisE 2) i≠0)
    (D:StationaryEightData R.T (basisE 2) (Finset.univ\I₀))
    (he:I₀=oddBunion∪{10,11}) (z:Fin 21) (hz:z∈D.Z) (j:Fin 2):z∉oddSetsA j:=by
  classical
  intro hi
  have hi':z∈oddSetsA j\I₀:=Finset.mem_sdiff.mpr ⟨hi,(Finset.mem_sdiff.mp (D.Zsub hz)).2⟩
  let a:Fin 21:=if j=0 then 1 else 3
  let b:Fin 21:=if j=0 then 6 else 7
  have hset:oddSetsA j\I₀={a,b}:=by rw [he];fin_cases j <;> decide
  have haC:a∈oddSetsC (if j=0 then 1 else 0):=by fin_cases j <;> decide
  have haNe:a≠b:=by fin_cases j <;> decide
  have haNot:=R.oldC_not_Z666 D (if j=0 then 1 else 0) a haC
  have hpair:=pair_exterior_Z_iff666 R.exact (basisE (oldAxis j)) (basisE (oppositeAxis j))
    (basisE 2) (oddBasisNZ _) (oddBasisNZ _) (oddSetsA j) I₀ (R.Aeq j) (oddSetsA_card j)
    hplane hn a b haNe hset
  rw [hset] at hi'
  rcases Finset.mem_insert.mp hi' with h|h
  · exact haNot (h ▸ hz)
  · have hbz:z=b:=Finset.mem_singleton.mp h
    have hVb:R.T.V b∈rowOnlyBank (K∙(basisE 2:V)):=hbz ▸ ((D.Zexact z).mp hz).2
    have haJ:a∈Finset.univ\I₀:=by rw [he];fin_cases j <;> decide
    exact haNot ((D.Zexact a).mpr ⟨haJ,hpair.mpr hVb⟩)

set_option maxHeartbeats 900000 in
theorem both_Csolo_extras_impossible666 (R:NormalOdd666 K) (I₀:Finset (Fin 21))
    (hB:∀j,oddSetsB j⊆I₀) (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (hn:∀i∈Finset.univ\I₀,wRow R.T (basisE 2) i≠0)
    (D:StationaryEightData R.T (basisE 2) (Finset.univ\I₀)) (F:FourRows666 D)
    (hZ:D.Z.card=1) (hC:∀j,(oddSetsC j\I₀).card≤1) (he:I₀=oddBunion∪{10,11}):False:=by
  classical
  obtain ⟨z,hze⟩:=Finset.card_eq_one.mp hZ
  have hz:z∈D.Z:=by rw [hze];simp
  have h3:3∈oddSetsC 0\I₀:=by rw [he];decide
  have h1:1∈oddSetsC 1\I₀:=by rw [he];decide
  obtain ⟨b,hb,hU3,hU1,hUz⟩:=sole_C_outsiders_common_row666 R I₀ hB hplane hn D F hZ hC 3 1 z h3 h1 hz
  obtain ⟨q,hq,hp,hα,hrest⟩:=Z_physical_selector666 D R.exact (oddBasisNZ _) hplane z hz
  let p:=wRow R.T (basisE 2) z
  let A:=Matrix.vecMulVec q p
  have hαnz:R.T.alpha A z≠0:=by change R.T.alpha A z=1 at hα;rw [hα];exact one_ne_zero
  have hDot:=alpha_nonzero_rowpoint666 b q p z hUz hαnz
  have hz3:3≠z:=fun hh=>R.oldC_not_Z666 D 0 3 (by decide) (hh.symm ▸ hz)
  have hz1:1≠z:=fun hh=>R.oldC_not_Z666 D 1 1 (by decide) (hh.symm ▸ hz)
  have hUnz:=minimal_U_nonzero (exact_minimal21 R.exact (by simp))
  have hP0:dotProduct p (basisE 0)=0:=alpha_zero_matching_pointrow666 _ b q p 3
    (oddBasisNZ _) hb (hUnz 3) (R.oldC_U_point666 0 3 (by decide)) hU3 hDot
    (hrest 3 (by rw [he];decide) hz3)
  have hP1:dotProduct p (basisE 1)=0:=alpha_zero_matching_pointrow666 _ b q p 1
    (oddBasisNZ _) hb (hUnz 1) (R.oldC_U_point666 1 1 (by decide)) hU1 hDot
    (hrest 1 (by rw [he];decide) hz1)
  have hα10:R.T.alpha A 10=0:=alpha_zero_point666 (basisE 0) q p 10 (R.oldC_U_point666 0 10 (by decide)) hP0
  have hα11:R.T.alpha A 11=0:=alpha_zero_point666 (basisE 1) q p 11 (R.oldC_U_point666 1 11 (by decide)) hP1
  let G:=activeSlice R.T.rotate A
  have hG:G⊆insert z oddBunion:=by
    intro i hi
    have hne:R.T.alpha A i≠0:=by simpa [G,activeSlice,MatrixTape.alpha] using hi
    by_cases hh:i=z
    · exact Finset.mem_insert.mpr (Or.inl hh)
    · by_cases hiI:i∈I₀
      · rw [he] at hiI
        rcases Finset.mem_union.mp hiI with hB'|hS
        · exact Finset.mem_insert_of_mem hB'
        · rcases Finset.mem_insert.mp hS with h10|h11
          · exact False.elim (hne (h10.symm ▸ hα10))
          · exact False.elim (hne ((Finset.mem_singleton.mp h11).symm ▸ hα11))
      · exact False.elim (hne (hrest i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hiI⟩) hh))
  have hLI:=oldB_exterior_subset_W_independent666 R I₀ hB hplane z hp G hG
  have hAtom:=actualA_from_independent_W666 R.exact q p hq hp G rfl hLI
  obtain ⟨j,hj⟩:=R.coverA G hAtom
  have hzG:z∈G:=by simpa [G,activeSlice,MatrixTape.alpha] using hαnz
  exact both_Csolo_Z_not_oldA666 R I₀ hplane hn D he z hz j (hj.symm ▸ hzG)

#print axioms both_Csolo_Z_not_oldA666
#print axioms both_Csolo_extras_impossible666
end M3Odd222
