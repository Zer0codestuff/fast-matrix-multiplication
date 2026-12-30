import PlaneRowThree

/-! Universal sharp physical-plane cap eight for length at most 21,
derived only from weak point capacity four and the native slice bounds. -/
open scoped BigOperators Matrix
namespace M3SharpPlane
open M3Foundation M3Conductor M3Native
variable {K P Q S I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem sharp_plane8 [Nonempty P] [Nonempty Q] [Nonempty S]
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21)
    (H:Submodule K (P→K)) (hH:Module.finrank K H=2)
    (G:Finset I) (hG:planeGroup T H G) : G.card≤8 := by
  classical
  by_contra hn
  have h9:G.card=9 := by
    have hh:=weak_plane9 hT hp hq hs hr H hH G hG
    omega
  have hHn : H≠⊥ := by intro he; rw [he,finrank_bot] at hH; omega
  obtain ⟨b,hb,hb0⟩ := (Submodule.ne_bot_iff _).mp hHn
  obtain ⟨a,ha,hli,_⟩ := pair_basis_of_nonzero H hH b hb hb0
  have hkdim := laneAnnihilator_finrank H
  rw [hp,hH] at hkdim
  have hKn : laneAnnihilator H≠⊥ := by
    intro he
    rw [he,finrank_bot] at hkdim
    omega
  obtain ⟨k,hk,hk0⟩ := (Submodule.ne_bot_iff _).mp hKn
  obtain ⟨_,hE,_,hcol⟩:=plane_nine_dimensions hT hp hq hs hr H G hG h9 a b k ha hb hli hk hk0
  let E:=planeTestSpace T G a b
  let R:=rowAggregate E
  have hER:E≤doubleBank H R :=
    le_trans (test_le_doubleBank E) (doubleBank_mono hcol le_rfl)
  have hdim:=Submodule.finrank_mono hER
  rw [doubleBank_finrank_two_left H R hH] at hdim
  change Module.finrank K E=3 at hE
  have hRupper:=Submodule.finrank_le R
  rw [Module.finrank_fintype_fun_eq_card,hs] at hRupper
  by_cases hR2:Module.finrank K R=2
  · exact plane_nine_rowTwo_impossible hT hp hq hs hr H hH G hG h9 a b k ha hb hli hk hk0 hR2
  · have hR3:Module.finrank K R=3 := by omega
    exact plane_nine_rowThree_impossible hT hp hq hs hr H hH G hG h9 a b k ha hb hli hk hk0 hR3

#print axioms sharp_plane8
end M3SharpPlane
