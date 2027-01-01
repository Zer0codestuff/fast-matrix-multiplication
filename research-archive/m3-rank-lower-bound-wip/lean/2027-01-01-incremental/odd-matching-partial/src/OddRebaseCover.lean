import OddFrameForced
import OddMaximality
import FirstConductorActual

/-! Exact two-label exchange preserves all three old test families:
each cyclic coefficient bank changes at no more than one index.
The genuine global maximality bound ensures those old six supports
are still the exhaustive families. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem slice3_eq_agree_away666 {T T':Tape} (h':T'.BrentExact) (j:Fin 21)
    (a r:V) (ha:a≠0) (hr:r≠0) (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (hAgree:∀i,i≠j→T.gamma (Matrix.vecMulVec a r) i=T'.gamma (Matrix.vecMulVec a r) i):
    activeSlice T' (Matrix.vecMulVec a r)=activeSlice T (Matrix.vecMulVec a r):=by
  classical
  have hagree:∀i,i≠j→(i∈activeSlice T (Matrix.vecMulVec a r)↔i∈activeSlice T' (Matrix.vecMulVec a r)):=by
    intro i hi
    simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [hAgree i hi]
  have h3':=(support3_of_agree_away h' (by simp) (noSupportFour_all_actual_fin3 h' (by simp)).1 a r ha hr j h3 hagree)
  exact (same_support_of_card_agree_away _ _ j (h3.trans h3'.symm) hagree).symm

theorem normal_of_six_supports666 (T:Tape) (h:T.BrentExact)
    (hmax:atomCount T≤6)
    (hA:∀j:Fin 2,activeSlice T.rotate (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))=oddSetsA j)
    (hB:∀j:Fin 2,activeSlice T.rotate.rotate (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))=oddSetsB j)
    (hC:∀j:Fin 2,activeSlice T (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))=oddSetsC j):
    ∃R:NormalOdd666 K,R.T=T:=by
  classical
  let A:Finset (Finset (Fin 21)):={oddSetsA 0,oddSetsA 1}
  let B:Finset (Finset (Fin 21)):={oddSetsB 0,oddSetsB 1}
  let C:Finset (Finset (Fin 21)):={oddSetsC 0,oddSetsC 1}
  have hA2:A.card=2:=by decide
  have hB2:B.card=2:=by decide
  have hC2:C.card=2:=by decide
  have hs (S:Tape) (L:Fin 2→Finset (Fin 21)) (hc:∀j,(L j).card=3)
      (he:∀j,activeSlice S (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))=L j):
      ({L 0,L 1}:Finset (Finset (Fin 21)))⊆cAtoms S:=by
    intro G hG
    have hex:∃j:Fin 2,L j=G:=by
      rcases Finset.mem_insert.mp hG with h|h
      · exact ⟨0,h.symm⟩
      · exact ⟨1,(Finset.mem_singleton.mp h).symm⟩
    obtain ⟨j,rfl⟩:=hex
    exact (mem_cAtoms _ _).mpr ⟨hc j,basisE (oldAxis j),basisE (oppositeAxis j),oddBasisNZ _,oddBasisNZ _,he j⟩
  have hAs:=hs T.rotate oddSetsA oddSetsA_card hA
  have hBs:=hs T.rotate.rotate oddSetsB oddSetsB_card hB
  have hCs:=hs T oddSetsC oddSetsC_card hC
  have hAl:=Finset.card_le_card hAs
  have hBl:=Finset.card_le_card hBs
  have hCl:=Finset.card_le_card hCs
  change A.card≤_ at hAl
  change B.card≤_ at hBl
  change C.card≤_ at hCl
  rw [hA2] at hAl
  rw [hB2] at hBl
  rw [hC2] at hCl
  unfold atomCount at hmax
  have hAe:A=cAtoms T.rotate:=Finset.eq_of_subset_of_card_le hAs (by rw [hA2];omega)
  have hBe:B=cAtoms T.rotate.rotate:=Finset.eq_of_subset_of_card_le hBs (by rw [hB2];omega)
  have hCe:C=cAtoms T:=Finset.eq_of_subset_of_card_le hCs (by rw [hC2];omega)
  have hcov (S:Tape) (L:Fin 2→Finset (Fin 21)) (he:({L 0,L 1}:Finset (Finset (Fin 21)))=cAtoms S):
      ∀G,CAtom S G→∃j,L j=G:=by
    intro G hG
    have hi:G∈({L 0,L 1}:Finset (Finset (Fin 21))):=he.symm ▸ (mem_cAtoms _ _).mpr hG
    rcases Finset.mem_insert.mp hi with h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,(Finset.mem_singleton.mp h).symm⟩
  exact ⟨⟨T,h,hA,hB,hC,hcov T.rotate oddSetsA hAe,hcov T.rotate.rotate oddSetsB hBe,hcov T oddSetsC hCe⟩,rfl⟩

set_option maxHeartbeats 900000 in
theorem odd_common_U_pair_rebase666 (R:NormalOdd666 K)
    (hmax:∀T':Tape,T'.BrentExact→atomCount T'≤6)
    (I₀:Finset (Fin 21)) (h7:I₀.card=7) (hB:∀j,oddSetsB j⊆I₀)
    (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (i j:Fin 21) (hij:i≠j) (hi:i∉I₀) (d lam:K) (hd:d≠0)
    (hU:R.T.U j=d•R.T.U i)
    (hcomb:wRow R.T (basisE 2) i+lam•wRow R.T (basisE 2) j=0):
    ∃R':NormalOdd666 K,∃H:Finset (Fin 21),H.card=8∧(∀l,oddSetsB l⊆H)∧
      ∀k∈H,wRow R'.T (basisE 2) k=0:=by
  classical
  let S:=R.T.rotate.rotate
  let c:Fin 21→K:=Pi.single i 1+Pi.single j (lam/d)
  let X:=S.U i+lam•S.U j
  let Y:=S.V i
  have hci:c i=1:=by simp [c,Pi.single_apply,hij]
  have hpair (p q q' s:Fin 3):∑k,c k*(S.U k p q*S.V k q' s)=X p q*Y q' s:=by
    have hV:S.V j=d•S.V i:=hU
    simp only [c,Pi.add_apply,add_mul,Finset.sum_add_distrib,Pi.single_apply]
    simp [X,Y,hV,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    field_simp [hd] <;> ring
  let S':=S.exchange i c X Y
  let T':=S'.rotate
  have he:S'.BrentExact:=R.exact.rotate.rotate.exchange i c X Y (by rw [hci];exact one_ne_zero) hpair
  have hExact:T'.BrentExact:=he.rotate
  have hUeq(k:Fin 21):T'.U k=R.T.U k:=by
    change S'.V k=S.V k
    by_cases hk:k=i <;> simp [S',MatrixTape.exchange,Y,hk]
  have hVeq(k:Fin 21) (hk:k≠j):T'.V k=R.T.V k:=by
    change S'.W k=S.W k
    by_cases hi':k=i
    · subst k
      simp [S',MatrixTape.exchange,hci]
    · have hck:c k=0:=by simp [c,Pi.single_apply,hk,hi']
      simp [S',MatrixTape.exchange,hi',hck]
  have hWeq(k:Fin 21) (hk:k≠i):T'.W k=R.T.W k:=by
    change S'.U k=S.U k
    simp [S',MatrixTape.exchange,hk]
  have hAe (l:Fin 2):activeSlice T'.rotate (Matrix.vecMulVec (basisE (oldAxis l)) (basisE (oppositeAxis l)))=oddSetsA l:=by
    rw [←R.Aeq l]
    exact slice3_eq_agree_away666 hExact.rotate i _ _ (oddBasisNZ _) (oddBasisNZ _) (R.A3 l)
      (fun k hk=>by change tracePairLin _ (R.T.U k)=tracePairLin _ (T'.U k);rw [hUeq])
  have hBe (l:Fin 2):activeSlice T'.rotate.rotate (Matrix.vecMulVec (basisE (oldAxis l)) (basisE (oppositeAxis l)))=oddSetsB l:=by
    rw [←R.Beq l]
    exact slice3_eq_agree_away666 hExact.rotate.rotate j _ _ (oddBasisNZ _) (oddBasisNZ _) (R.B3 l)
      (fun k hk=>by change tracePairLin _ (R.T.V k)=tracePairLin _ (T'.V k);rw [hVeq k hk])
  have hCe (l:Fin 2):activeSlice T' (Matrix.vecMulVec (basisE (oldAxis l)) (basisE (oppositeAxis l)))=oddSetsC l:=by
    rw [←R.Ceq l]
    exact slice3_eq_agree_away666 hExact i _ _ (oddBasisNZ _) (oddBasisNZ _) (R.C3 l)
      (fun k hk=>by change tracePairLin _ (R.T.W k)=tracePairLin _ (T'.W k);rw [hWeq k hk])
  obtain ⟨R',hR'⟩:=normal_of_six_supports666 T' hExact (hmax T' hExact) hAe hBe hCe
  let H:=insert i I₀
  refine ⟨R',H,by rw [Finset.card_insert_of_notMem hi,h7],fun l=>Finset.Subset.trans (hB l) (Finset.subset_insert _ _),?_⟩
  intro k hk
  rw [hR']
  by_cases hk':k=i
  · subst k
    change Matrix.vecMul (basisE 2) (S'.U i)=0
    simp only [S',MatrixTape.exchange,ite_true,X]
    rw [Matrix.vecMul_add,Matrix.vecMul_smul]
    exact hcomb
  · have hm:k∈I₀:=(Finset.mem_insert.mp hk).resolve_left hk'
    change wRow T' (basisE 2) k=0
    unfold wRow
    rw [hWeq k hk']
    exact hplane k hm

#print axioms slice3_eq_agree_away666
#print axioms normal_of_six_supports666
#print axioms odd_common_U_pair_rebase666
end M3Odd222
