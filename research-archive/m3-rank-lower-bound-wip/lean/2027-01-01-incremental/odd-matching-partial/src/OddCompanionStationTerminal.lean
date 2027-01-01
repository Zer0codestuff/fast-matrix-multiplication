import OddPairAndCompanion

/-! A companion plane disjoint from two old B stations cannot be
saturated when each of the only two old A stations meets their old
interior. This is purely literal station support geometry. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem saturated_plane_nonzero_exterior666 {T:Tape} (h:T.BrentExact)
    (r:Fin 3→K) (hr:r≠0) (H:Finset (Fin 21)) (h8:H.card=8)
    (hH:∀i∈H,wRow T r i=0):∀i∈Finset.univ\H,wRow T r i≠0:=by
  classical
  intro i hi he
  have hker:Module.finrank K (dotLin r).ker=2:=by
    have hd:=nonzeroForm_ker_finrank (dotLin r) (fun hz=>hr (dotLin_injective (by simpa using hz)))
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
    omega
  have hcap:=exact_plane_capacity8 h.rotate.rotate (by simp) _ hker (insert i H) (by
    intro j hj
    apply (wRow_eq_zero_iff T r j).mp
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact he
    · exact hH j hj)
  rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi).2,h8] at hcap
  omega

set_option maxHeartbeats 800000 in
theorem odd_companion_station_impossible666
    {T:Tape} (h:T.BrentExact) (I₀ H:Finset (Fin 21)) (w:Fin 3→K) (hw:w≠0)
    (h8:H.card=8) (hdisj:Disjoint H I₀) (hplane:∀i∈H,wRow T.rotate w i=0)
    (q p t b:Fin 2→Fin 3→K)
    (hq:∀j,q j≠0) (hp:∀j,p j≠0) (ht:∀j,t j≠0) (hb:∀j,b j≠0)
    (hA:∀j,(activeSlice T.rotate (Matrix.vecMulVec (q j) (p j))).card=3)
    (hB:∀j,(activeSlice T.rotate.rotate (Matrix.vecMulVec (t j) (b j))).card=3)
    (hAdisj:Disjoint (activeSlice T.rotate (Matrix.vecMulVec (q 0) (p 0)))
      (activeSlice T.rotate (Matrix.vecMulVec (q 1) (p 1))))
    (hBdistinct:b 0∉K∙b 1)
    (hBinside:∀j,activeSlice T.rotate.rotate (Matrix.vecMulVec (t j) (b j))⊆I₀)
    (hAmeet:∀j,(activeSlice T.rotate (Matrix.vecMulVec (q j) (p j))∩I₀).Nonempty)
    (hAcover:∀G,CAtom T.rotate G→G=activeSlice T.rotate (Matrix.vecMulVec (q 0) (p 0))∨
      G=activeSlice T.rotate (Matrix.vecMulVec (q 1) (p 1))):False:=by
  classical
  have hn:=saturated_plane_nonzero_exterior666 h.rotate w hw H h8 hplane
  have hBext (j:Fin 2):activeSlice T.rotate.rotate (Matrix.vecMulVec (t j) (b j))⊆Finset.univ\H:=by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hh=>Finset.disjoint_left.mp hdisj hh (hBinside j hi)⟩
  obtain ⟨a,ha,h3⟩:=two_full_exterior_extract666 h.rotate w hw H h8 hplane hn
    (t 0) (b 0) (t 1) (b 1) (ht 0) (hb 0) (ht 1) (hb 1) hBdistinct (hB 0) (hB 1) (hBext 0) (hBext 1)
  let G:=activeSlice T.rotate (Matrix.vecMulVec a w)
  have hG:CAtom T.rotate G:=⟨h3,a,w,ha,hw,rfl⟩
  rcases hAcover G hG with h0|h1
  · have hd:Disjoint G (activeSlice T.rotate (Matrix.vecMulVec (q 1) (p 1))):=h0.symm ▸ hAdisj
    have hcross:=exact_saturated_plane8_no_cross h.rotate (by simp) a (q 1) w (p 1)
      ha (hq 1) hw (hp 1) h3 (hA 1) hd H h8 hplane
    obtain ⟨i,hi⟩:=hAmeet 1
    exact Finset.disjoint_left.mp hdisj (hcross (Finset.mem_inter.mp hi).1) (Finset.mem_inter.mp hi).2
  · have hd:Disjoint G (activeSlice T.rotate (Matrix.vecMulVec (q 0) (p 0))):=h1.symm ▸ hAdisj.symm
    have hcross:=exact_saturated_plane8_no_cross h.rotate (by simp) a (q 0) w (p 0)
      ha (hq 0) hw (hp 0) h3 (hA 0) hd H h8 hplane
    obtain ⟨i,hi⟩:=hAmeet 0
    exact Finset.disjoint_left.mp hdisj (hcross (Finset.mem_inter.mp hi).1) (Finset.mem_inter.mp hi).2

#print axioms saturated_plane_nonzero_exterior666
#print axioms odd_companion_station_impossible666
end M3Odd222
