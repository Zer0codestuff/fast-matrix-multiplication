import E1430Proof05
import E1430Proof06B
import PlaneSmallRank730


/- Exact body of APlaneClosure1430.lean; imports hoisted. -/
/-! Complete A-side alternatives: at least six plane labels, at most
seven by the old C-station crossing, and both exact alternatives fail. -/
open scoped Matrix BigOperators
namespace M3Low1430
open M3Low223 M3Low627 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem A_plane_le_seven1430 (R:Raw1430 K) (F:HeldFrames1430 R):
    (plane730 (SA1430 R) (R.A.row 0)).card≤7:=by
  exact plane730_le_seven R.exact.rotate (R.A.col 0) (R.A.col 1) (R.A.row 0) (R.A.row 1)
    (R.A.colNZ 0) (R.A.colNZ 1) (R.A.rowNZ 0) (R.A.rowNZ 1)
    (by rw [R.A.support 0];decide) (by rw [R.A.support 1];decide)
    (by rw [R.A.support 0,R.A.support 1];decide) 3 (by rw [R.A.support 1];decide)
    (SA_C0_outside_plane1430 R F).1

theorem A_plane_exact6_impossible1430 (R:Raw1430 K) (F:HeldFrames1430 R)
    (E:EightSplit1430 (SB1430 R) (R.B.col 0) IB8_1430 B0set1430)
    (h6:plane730 (SA1430 R) (R.A.row 0)=IA6_1430):False:=by
  classical
  let T:=SA1430 R
  let r:=R.A.row 0
  let a:=R.A.col 0
  let J:=Finset.univ\IA6_1430
  have hT:T.BrentExact:=R.exact.rotate
  have hr:r≠0:=R.A.rowNZ 0
  have ha:a≠0:=R.A.colNZ 0
  have hI₀:=SA_IA6_plane1430 R F
  have hn:∀i∈J,wRow T r i≠0:=fun i hi hz=>
    (Finset.mem_sdiff.mp hi).2 (h6▸(mem_plane730 T r i).mpr hz)
  have hOnly:∀H⊆IA6_1430,CAtom T.rotate.rotate H→H=C1set1430:=by
    intro H hH hA
    obtain ⟨j,hj⟩:=SA_coverB1430 R H hA
    rw [←hj] at hH ⊢
    fin_cases j
    · exact False.elim ((by decide:¬ setsC1430 0⊆IA6_1430) hH)
    · rfl
    · exact False.elim ((by decide:¬ setsC1430 2⊆IA6_1430) hH)
  have hRank:=plane_small_projected_rank730 hT r (R.C.col 1) (R.C.row 1)
    hr (R.C.colNZ 1) (R.C.rowNZ 1) IA6_1430 C1set1430 (by decide)
    (R.C.support 1) (by decide) (by decide)
    ((raw1430_geometry R).AC 0 1 |>.mpr (by decide)) hOnly
  have hL:activeSlice T (Matrix.vecMulVec a r)=A0set1430:=R.A.support 0
  have hrow:∀i∈A0set1430,T.V i∈rowOnlyBank (K∙r):=by
    intro i hi
    exact rankOne_support3_transpose_bank hT a r ha hr (by simp) (by rw [hL];decide) i (by rwa [hL])
  rcases plane_six_probe_hyperplane730 hT r hr IA6_1430 A0set1430 (by decide)
      hI₀ hn hRank hrow 6 (by decide) (by decide) with hs|hp
  · obtain ⟨q,p,hq,hp,hx,hz⟩:=hs
    exact A_exact6_no_selector1430 R F q p hq hp hx hz
  · obtain ⟨x,y,hxy⟩:=hp
    obtain ⟨H,K',v,hv,h7,h5,hH,hK,hcomp,hW,hKrank⟩:=
      exact_six_partition730 hT a r ha hr IA6_1430 A0set1430 (by decide)
        hI₀ hn hL (by decide) hRank 6 (by decide) (by decide) x y hxy
    have hd:Disjoint H A0set1430:=by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have hh:i∈J\H:=by rw [hcomp];exact Finset.mem_union_left _ hj
      exact (Finset.mem_sdiff.mp hh).2 hi
    exact A_high_ray_impossible1430 R F E H v hv h7 hH hd (fun i hi=>hn i (hH hi)) hW

theorem raw1430_impossible (R:Raw1430 K):False:=by
  classical
  obtain ⟨F⟩:=heldFrames1430_exists R
  obtain ⟨FB⟩:=framesB1430_exists R
  obtain ⟨E⟩:=B_stationary_split1430 R FB
  let I₀:=plane730 (SA1430 R) (R.A.row 0)
  have hsub:IA6_1430⊆I₀:=fun i hi=>(mem_plane730 _ _ _).mpr (SA_IA6_plane1430 R F i hi)
  have hlo:=Finset.card_le_card hsub
  change 6≤I₀.card at hlo
  have hhi:I₀.card≤7:=A_plane_le_seven1430 R F
  by_cases h7:I₀.card=7
  · exact A_exact7_rank_contrad1430 R F FB E h7
  · have h6:I₀.card=6:=by omega
    exact A_plane_exact6_impossible1430 R F E (Finset.eq_of_subset_of_card_le hsub (by rw [h6];decide)).symm

theorem physical1430_impossible {I:Type*} [Fintype I] [DecidableEq I]
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:M3Graph.PhysicalNumbering T M3Graph.ns223) (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (hg:N.family.graph=⟨14,30,22⟩):False:=by
  obtain ⟨R⟩:=raw1430_of_canonical N h hI hg
  exact raw1430_impossible R

#print axioms raw1430_impossible
#print axioms physical1430_impossible
end M3Low1430
