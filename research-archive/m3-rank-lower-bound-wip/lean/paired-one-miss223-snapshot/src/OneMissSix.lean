import OneMissPlane

/-! Exact-six local case: reuse the already verified critical
hyperplane and seven/five split. The companion plane cannot contain
one member of either crossing C station without the whole triple. -/
open scoped Matrix BigOperators
namespace M3OneMiss
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3Twin M3Low223
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem one_miss_invariant_cross
    {T:Tape} (h:T.BrentExact) {D:OneMissStations T} (J:OneMissIncidence D)
    (H G:Finset (Fin 21)) (w:Fin 3→K)
    (hH:∀i∈H,wRow T (D.r J.c) i∈K∙w)
    (hG:G=(Finset.univ\J.I₆)\H)
    (hz:∀i∈G,wRow T.rotate w i=0)
    (hn:∀i∈Finset.univ\G,wRow T.rotate w i≠0):False := by
  classical
  have hnY:=J.y_nonzero_distinct h
  have hk:∃j:Fin 2,J.y j∉H:=by
    by_cases h0:J.y 0∉H
    · exact ⟨0,h0⟩
    · by_cases h1:J.y 1∉H
      · exact ⟨1,h1⟩
      · have hy0:=hH _ (not_not.mp h0)
        have hy1:=hH _ (not_not.mp h1)
        have hw:w∈K∙wRow T (D.r J.c) (J.y 1):=
          common_nonzero_line _ _ _ (hnY.1 1) hy1 (Submodule.mem_span_singleton_self _)
        exact False.elim (hnY.2 ((Submodule.span_singleton_le_iff_mem _ _).mpr hw hy0))
  obtain ⟨j,hj⟩:=hk
  have hyG:J.y j∈G:=by
    rw [hG]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(J.yOutside j).1⟩,hj⟩
  have hyU:=D.U_C_point h (J.cy j) (J.y j) (J.yC j)
  obtain ⟨v,hv⟩:=pointBank_outer_exists (D.a (J.cy j)) (T.U (J.y j)) hyU
  have hv0:v≠0:=by
    intro he
    have hu:=minimal_U_nonzero (exact_minimal21 h (by simp)) (J.y j)
    exact hu (by rw [hv,he,Matrix.vecMulVec_zero])
  have he:wRow T.rotate w (J.y j)=0:=hz _ hyG
  change Matrix.vecMul w (T.U (J.y j))=0 at he
  rw [hv,Matrix.vecMul_vecMulVec] at he
  have hwa:dotProduct w (D.a (J.cy j))=0:=(smul_eq_zero.mp he).resolve_right hv0
  obtain ⟨i,hi⟩:=J.Cinside j
  have hiG:i∉G:=by rw [hG];intro hm;exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hm).1).2 (Finset.mem_inter.mp hi).2
  have hu:=D.U_C_point h (J.cy j) i (Finset.mem_inter.mp hi).1
  have hh:wRow T.rotate w i=0:=point_column_vecMul_zero _ _ _ hu hwa
  exact hn i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hiG⟩) hh

set_option maxHeartbeats 800000 in
theorem one_miss_exact6
    {T:Tape} (h:T.BrentExact) {D:OneMissStations T} (J:OneMissIncidence D)
    (hn:∀i∈Finset.univ\J.I₆,wRow T (D.r J.c) i≠0):False := by
  classical
  let a:=D.a J.c
  let r:=D.r J.c
  let L:=D.C J.c
  let t:=D.t 0
  let b:=D.b 0
  let I₀:=J.I₆
  have hRank:=plane_small_projected_rank730 h r t b (D.rNZ J.c) (D.tNZ 0) (D.bNZ 0)
    I₀ (D.B 0) J.I₆card.le (D.Beq 0) (D.Bcard 0) J.missed (J.miss_orth h)
    (fun G hG hAtom=>J.only_old_B_in_plane h I₀ J.I₆zero G hG hAtom)
  have hrow:∀i∈L,T.V i∈rowOnlyBank (K∙r):=by
    intro i hi
    exact rankOne_support3_transpose_bank h a r (D.aNZ J.c) (D.rNZ J.c) (by simp) (D.C3 J.c) i
      (by rwa [D.Ceq])
  have hxJ:J.X∈Finset.univ\I₀:=by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hi
    have hx:J.X∈activeSlice T (Matrix.vecMulVec a r):=by rw [D.Ceq];exact J.Xold
    have he:T.gamma (Matrix.vecMulVec a r) J.X≠0:=by simpa [activeSlice] using hx
    exact he (by rw [gamma_outer_wRow,J.I₆zero _ hi,zero_dotProduct])
  rcases plane_six_probe_hyperplane730 h r (D.rNZ J.c) I₀ L J.I₆card J.I₆zero hn hRank hrow
    J.X J.Xold hxJ with hs|hp
  · obtain ⟨q,p,hq,hp,hα,hsel⟩:=hs
    exact one_miss_selector_impossible h a r q p t b (D.aNZ J.c) (D.rNZ J.c) hq hp (D.tNZ 0) (D.bNZ 0)
      (D.C3 J.c) I₀ (D.B 0) J.I₆zero (D.Beq 0) (D.Bcard 0) J.missed J.X (by rw [D.Ceq];exact J.Xold)
      hα hsel (D.q 0) (D.p 0) (D.q 1) (D.p 1) (D.qNZ 0) (D.pNZ 0) (D.qNZ 1) (D.pNZ 1)
      (D.A3 0) (D.A3 1) D.Arows (by rw [D.Aeq];exact J.XnotA0) (by rw [D.Aeq];exact J.XnotA1)
      (by intro H hH;rw [D.Aeq,D.Aeq];exact D.Acover H hH)
      (by intro i hi;rw [D.Aeq,D.Aeq];exact J.extras i hi)
  · obtain ⟨x,y,hxy⟩:=hp
    obtain ⟨H,K',w,hw,h7,h5,hH,hK,hcomp,hW,hK3⟩:=
      exact_six_partition730 h a r (D.aNZ J.c) (D.rNZ J.c) I₀ L J.I₆card J.I₆zero hn
        (D.Ceq J.c) (D.Ccard J.c) hRank J.X J.Xold hxJ x y hxy
    have hcomp' := high_group_companion730 h r w (D.rNZ J.c) hw I₀ H L K'
      J.I₆card J.I₆zero hH h7 (D.Ccard J.c) hcomp hW hK3
    dsimp only at hcomp'
    exact one_miss_invariant_cross h J H ((Finset.univ\I₀)\H) w hW rfl hcomp'.2.1 hcomp'.2.2

theorem one_miss_local_impossible {T:Tape} (h:T.BrentExact)
    {D:OneMissStations T} (J:OneMissIncidence D):False:=by
  classical
  let I₀:=planeLabels T (D.r J.c)
  have hi:J.I₆⊆I₀:=fun i hi=>(mem_planeLabels T _ i).mpr (J.I₆zero i hi)
  have hLow:=Finset.card_le_card hi
  rw [J.I₆card] at hLow
  have hHigh:I₀.card≤8:=planeLabels_le_eight h (by simp) (D.r J.c) (D.rNZ J.c)
  have hplane:∀i∈I₀,wRow T (D.r J.c) i=0:=fun i hi=>(mem_planeLabels T _ i).mp hi
  have hn:∀i∈Finset.univ\I₀,wRow T (D.r J.c) i≠0:=by
    intro i hi hz
    exact (Finset.mem_sdiff.mp hi).2 ((mem_planeLabels T _ i).mpr hz)
  have hc:I₀.card=6∨I₀.card=7∨I₀.card=8:=by omega
  rcases hc with h6|h7|h8
  · have he:J.I₆=I₀:=Finset.eq_of_subset_of_card_le hi (by rw [J.I₆card,h6])
    exact one_miss_exact6 h J (by rw [he];exact hn)
  · exact one_miss_exact7 h (by simp) (D.r J.c) (D.a J.c) (D.rNZ J.c) (D.aNZ J.c)
      (D.C3 J.c) (D.t 0) (D.b 0) (D.tNZ 0) (D.bNZ 0) (J.miss_orth h)
      I₀ (D.B 0) (D.A 1) h7 hplane hn (D.Beq 0) (D.Bcard 0) (J.missed.trans hi)
      (fun G hG hAtom=>J.only_old_B_in_plane h I₀ hplane G hG hAtom)
      (D.p 1) (D.pNZ 1) (D.Acard 1) J.missA1 (D.W_A_row h 1)
      J.e J.f J.efNe
      (Finset.mem_sdiff.mpr ⟨hi (Finset.mem_sdiff.mp J.ePlane).1,(Finset.mem_sdiff.mp J.ePlane).2⟩)
      (Finset.mem_sdiff.mpr ⟨hi (Finset.mem_sdiff.mp J.fPlane).1,(Finset.mem_sdiff.mp J.fPlane).2⟩)
      J.eA1 J.fA1
  · exact J.plane8_impossible h (by simp) I₀ h8 hplane

#print axioms one_miss_invariant_cross
#print axioms one_miss_exact6
#print axioms one_miss_local_impossible
end M3OneMiss
