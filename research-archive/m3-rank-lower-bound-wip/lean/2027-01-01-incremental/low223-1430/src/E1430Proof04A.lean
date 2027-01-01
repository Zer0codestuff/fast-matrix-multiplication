import E1430Proof03
import OneMissProbe


/- Exact body of BPlaneSelector1430.lean; imports hoisted. -/
/-! The exact-seven alternative of the B-defining plane is impossible:
one native probe erases the extra A0 solo, then reciprocal probes
isolate the two missed triples. -/
open scoped Matrix BigOperators
namespace M3Low1430
open M3Low223 M3Low627 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem B_selector_erase_extra1430 (R:Raw1430 K) (F:FramesB1430 R)
    (p:Fin 3→K) (hX: (SB1430 R).V 7=Matrix.vecMulVec (F.C0.d 2) (R.B.col 0))
    (hzero:∀i∉IB7_1430,i≠7→(SB1430 R).alpha (Matrix.vecMulVec (F.C0.d 2) p) i=0):
    (SB1430 R).alpha (Matrix.vecMulVec (F.C0.d 2) p) 6=0:=by
  classical
  let T:=SB1430 R
  let q:=F.C0.d 2
  let c:=R.C.row 0
  let c':=R.C.row 1
  let t:=R.B.col 0
  let qg:=R.A.row 0
  have ht:t≠0:=R.B.colNZ 0
  have hc':c'≠0:=R.C.rowNZ 1
  have hq:q≠0:=F.C0.dNZ 2
  have hqg:qg≠0:=R.A.rowNZ 0
  have hT:T.BrentExact:=R.exact.rotate.reverse
  have hqout:q∉K∙qg:=old_span_exterior1430 hT.rotate qg (R.A.col 0) q hqg
    (R.A.colNZ 0) hq A0set1430 (SB_A_support1430 R 0) (by decide)
    7 (by decide) t hX
  have hsep:qg∉K∙q:=fun hh=>hqout (same_span_symm1430 _ _ hqg hh)
  have hcsep:c∉K∙c':=pair_not_parallel1430 R.C.row (raw1430_geometry R).CrowLI (by decide)
  obtain ⟨r,hr,hc⟩:=row_separated_probe627 c' c hc' hcsep
  let a:=F.B0.d 0
  have hm:=SB_old_miss1430 R
  have heout:F.A0.d 2∉K∙c':=old_span_exterior1430 hT.rotate.rotate c' (R.C.col 1)
    (F.A0.d 2) hc' (R.C.colNZ 1) (F.A0.dNZ 2) C1set1430
    (SB_B_support1430 R 1) (by decide) 6 (by decide) (R.A.col 0) (F.A0.hV 2)
  have hezero:dotProduct t (F.A0.d 2)=0:=
    (wRow_outer_vanish1430 _ _ _ _ (F.A0.hV 2) (R.A.colNZ 0)).mp (SB_extra6_plane1430 R F)
  have her:dotProduct r (F.A0.d 2)≠0:=separating_third_plane1430 c' c (F.A0.d 2) t r hc'
    heout ht hm.2 hm.1 hezero (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm])
  have ha:dotProduct (R.A.col 0) a≠0:=by
    have hu:T.alpha (Matrix.vecMulVec qg (R.A.col 0)) 1≠0:=by
      have hh:(1:Fin 21)∈activeSlice T.rotate (Matrix.vecMulVec qg (R.A.col 0)):=by
        rw [SB_A_support1430 R 0];decide
      change T.rotate.gamma (Matrix.vecMulVec qg (R.A.col 0)) 1≠0
      exact (Finset.mem_filter.mp hh).2
    rw [alpha_outer_explicit1430 _ _ _ _ _ (F.B0.hV 0)] at hu
    exact fun hz=>hu (by simp [a,hz])
  have hγ: T.gamma (Matrix.vecMulVec a r) 6≠0:=by
    rw [gamma_outer_explicit1430 _ _ _ _ _ (F.A0.hV 2)]
    exact mul_ne_zero her ha
  obtain ⟨ell,hell,hellg⟩:=row_separated_probe627 q qg hq hsep
  let z:=F.A0.d 2
  have heq:dotProduct ell q=0:=by rwa [dotProduct_comm]
  have heqg:dotProduct ell qg≠0:=by rwa [dotProduct_comm]
  let coeff:Fin 21→K:=fun i=>T.gamma (Matrix.vecMulVec a r) i*
      T.alpha (Matrix.vecMulVec q p) i*dotProduct ell ((T.V i).mulVec z)
  have hsum:∑i,coeff i=0:=M3OneMiss.native_selector_scalar_zero hT q p a r ell z heq
  have hkill (i:Fin 21) (hi:i≠6):coeff i=0:=by
    by_cases hxi:i=7
    · subst i
      have hVX:T.V 7∈pointBank q:=by rw [hX];exact pointBank_outer730 _ _
      have hz:=M3OneMiss.point_scalar_zero q ell z (T.V 7) hVX heq
      simp [coeff,hz]
    · by_cases hm:i∈IB7_1430
      · have hh:i=1∨i=3∨i=4∨i=5∨i=9∨i=10:=by simp [IB7_1430] at hm;tauto
        rcases hh with rfl|rfl|rfl|rfl|rfl|rfl
        · have hz:dotProduct ell ((T.V 1).mulVec z)=0:=by
            rw [show T.V 1=Matrix.vecMulVec qg (F.A0.b 1) from F.A0.hU 1,
              M3OneMiss.eval_outer_scalar,dotProduct_comm (F.A0.b 1) z]
            rw [show dotProduct z (F.A0.b 1)=0 from F.A0.cross 2 1 (by decide),zero_mul]
          simp [coeff,hz]
        · have hz:T.gamma (Matrix.vecMulVec a r) 3=0:=by
            rw [gamma_outer_explicit1430 _ _ _ _ _ (F.B0.hU 1),
              show dotProduct (F.B0.b 1) a=0 from by rw [dotProduct_comm];exact F.B0.cross 0 1 (by decide),mul_zero]
          simp [coeff,hz]
        · have hz:T.gamma (Matrix.vecMulVec a r) 4=0:=by
            rw [gamma_outer_explicit1430 _ _ _ _ _ (F.B1.hU 0),dotProduct_comm r c',hr,zero_mul]
          simp [coeff,hz]
        · have hz:T.gamma (Matrix.vecMulVec a r) 5=0:=by
            rw [gamma_outer_explicit1430 _ _ _ _ _ (F.B1.hU 1),dotProduct_comm r c',hr,zero_mul]
          simp [coeff,hz]
        · have hz:T.gamma (Matrix.vecMulVec a r) 9=0:=by
            rw [gamma_outer_explicit1430 _ _ _ _ _ (F.B0.hU 2),
              show dotProduct (F.B0.b 2) a=0 from by rw [dotProduct_comm];exact F.B0.cross 0 2 (by decide),mul_zero]
          simp [coeff,hz]
        · have hz:T.gamma (Matrix.vecMulVec a r) 10=0:=by
            rw [gamma_outer_explicit1430 _ _ _ _ _ (F.B1.hU 2),dotProduct_comm r c',hr,zero_mul]
          simp [coeff,hz]
      · have hz:T.alpha (Matrix.vecMulVec q p) i=0:=hzero i hm hxi
        change T.gamma (Matrix.vecMulVec a r) i*T.alpha (Matrix.vecMulVec q p) i*dotProduct ell ((T.V i).mulVec z)=0
        rw [hz,mul_zero,zero_mul]
  have hs:∑i,coeff i=coeff 6:=by
    apply Finset.sum_eq_single 6
    · intro i hi hne;exact hkill i hne
    · simp
  rw [hs] at hsum
  have hEval:dotProduct ell ((T.V 6).mulVec z)≠0:=by
    rw [show T.V 6=Matrix.vecMulVec qg (F.A0.b 2) from F.A0.hU 2,
      M3OneMiss.eval_outer_scalar,dotProduct_comm (F.A0.b 2) z]
    exact mul_ne_zero (F.A0.own 2) heqg
  have hsum':T.gamma (Matrix.vecMulVec a r) 6*
      T.alpha (Matrix.vecMulVec q p) 6*dotProduct ell ((T.V 6).mulVec z)=0:=hsum
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hsum').resolve_right hEval)).resolve_left hγ

theorem B_plane_exact7_impossible1430 (R:Raw1430 K) (F:FramesB1430 R)
    (h7:plane730 (SB1430 R) (R.B.col 0)=IB7_1430):False:=by
  classical
  let T:=SB1430 R
  let q:=F.C0.d 2
  have hT:T.BrentExact:=R.exact.rotate.reverse
  have hs:activeSlice T (Matrix.vecMulVec (R.B.row 0) (R.B.col 0))=B0set1430:=SB_C_support1430 R 0
  have hX:T.V 7=Matrix.vecMulVec q (R.B.col 0):=F.C0.hV 2
  obtain ⟨p,hp,hα,hzero⟩:=exact_seven_selector_literal_col hT (by simp)
    (R.B.row 0) (R.B.col 0) q (R.B.rowNZ 0) (R.B.colNZ 0) (F.C0.dNZ 2)
    (by rw [hs];decide) IB7_1430 (by decide) (SB_IB7_plane1430 R F)
    (by intro i hi hz;exact (Finset.mem_sdiff.mp hi).2 (h7▸(mem_plane730 T _ i).mpr hz))
    7 (by rw [hs];decide) hX
  have he:=B_selector_erase_extra1430 R F p hX hzero
  have hsep0:R.C.row 0∉K∙R.C.row 1:=pair_not_parallel1430 R.C.row (raw1430_geometry R).CrowLI (by decide)
  have hsep1:R.C.row 1∉K∙R.C.row 0:=pair_not_parallel1430 R.C.row (raw1430_geometry R).CrowLI (by decide)
  have hz:∀i,i≠7→(∀j,i≠idxC0_1430 j)→(∀j,i≠idxC1_1430 j)→
      T.alpha (Matrix.vecMulVec q p) i=0:=by
    intro i hi h0 h1
    by_cases hm:i∈IB7_1430
    · have h6:i=6:=by
        simp [IB7_1430] at hm
        have h00:=h0 0;have h01:=h0 1;have h02:=h0 2
        have h10:=h1 0;have h11:=h1 1;have h12:=h1 2
        simp [idxC0_1430,idxC1_1430] at h00 h01 h02 h10 h11 h12
        tauto
      rwa [h6]
    · exact hzero i hm hi
  have hVX:T.V 7∈pointBank q:=by rw [hX];exact pointBank_outer730 _ _
  apply point_selector_actual1430 hT q p (F.C0.dNZ 2) hp 7 hα _ (SB_AX7_absent1430 R)
  intro i hi
  by_cases hx:i=7
  · rwa [hx]
  · by_cases h0:∃j,i=idxC0_1430 j
    · obtain ⟨j,rfl⟩:=h0
      exact isolate_first_missed1430 hT q p _ _ _ _ (R.C.rowNZ 1) hsep0 _ _
        F.B0 F.B1 7 hVX (by decide) hz j hi
    · by_cases h1:∃j,i=idxC1_1430 j
      · obtain ⟨j,rfl⟩:=h1
        exact isolate_first_missed1430 hT q p _ _ _ _ (R.C.rowNZ 0) hsep1 _ _
          F.B1 F.B0 7 hVX (by decide) (fun i hi h1 h0=>hz i hi h0 h1) j hi
      · exact False.elim (hi (hz i hx (by simpa using h0) (by simpa using h1)))

#print axioms B_selector_erase_extra1430
#print axioms B_plane_exact7_impossible1430
end M3Low1430
