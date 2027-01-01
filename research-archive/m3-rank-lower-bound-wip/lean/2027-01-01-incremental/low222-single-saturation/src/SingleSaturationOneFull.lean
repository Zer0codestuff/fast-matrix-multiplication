import SingleSaturationReindex
import ArbitraryPlaneExtract730

/-! One complete exterior triple and one interior label of the other
triple likewise force a new actual old-A atom. This generic physical
connector is used in the one-miss plane-six/seven/eight leaves. -/
open scoped Matrix BigOperators
namespace M3Single222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3Low223 M3Odd222
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}

set_option maxHeartbeats 800000 in
theorem companion_one_full_generic (h:T.BrentExact) (hI:Fintype.card I=21)
    (I₀ H:Finset I) (w:Fin 3→K) (hw:w≠0)
    (h8:H.card=8) (hdisj:Disjoint H I₀) (hplane:∀i∈H,wRow T.rotate w i=0)
    (q p t b:Fin 2→Fin 3→K)
    (hq:∀j,q j≠0) (hp:∀j,p j≠0) (ht:∀j,t j≠0) (hb:∀j,b j≠0)
    (hA:∀j,(activeSlice T.rotate (Matrix.vecMulVec (q j) (p j))).card=3)
    (hB:∀j,(activeSlice T.rotate.rotate (Matrix.vecMulVec (t j) (b j))).card=3)
    (hAdisj:Disjoint (activeSlice T.rotate (Matrix.vecMulVec (q 0) (p 0)))
      (activeSlice T.rotate (Matrix.vecMulVec (q 1) (p 1))))
    (hBdisj:Disjoint (activeSlice T.rotate.rotate (Matrix.vecMulVec (t 0) (b 0)))
      (activeSlice T.rotate.rotate (Matrix.vecMulVec (t 1) (b 1))))
    (hBinside:activeSlice T.rotate.rotate (Matrix.vecMulVec (t 0) (b 0))⊆I₀)
    (hBinter:(activeSlice T.rotate.rotate (Matrix.vecMulVec (t 1) (b 1))∩H).Nonempty)
    (hAmeet:∀j,(activeSlice T.rotate (Matrix.vecMulVec (q j) (p j))∩I₀).Nonempty)
    (hAcover:∀G,CAtom T.rotate G→G=activeSlice T.rotate (Matrix.vecMulVec (q 0) (p 0))∨
      G=activeSlice T.rotate (Matrix.vecMulVec (q 1) (p 1))):False:=by
  classical
  let e:Fin 21≃I:=(Fintype.equivFinOfCardEq hI).symm
  let S:=reindex730 e T.rotate
  let f:=e.symm.toEmbedding
  let H':=H.map f
  have hmap (L:Finset I) (j:Fin 21):j∈L.map f↔e j∈L:=by
    constructor
    · intro hj
      obtain ⟨i,hi,he⟩:=Finset.mem_map.mp hj
      change e.symm i=j at he
      simpa [←he] using hi
    · intro hj
      exact Finset.mem_map.mpr ⟨e j,hj,by simp [f]⟩
  have hBmap (j:Fin 2):activeSlice S.rotate (Matrix.vecMulVec (t j) (b j))=
      (activeSlice T.rotate.rotate (Matrix.vecMulVec (t j) (b j))).map f:=
    reindex730_activeSlice e T.rotate.rotate _
  have hH':H'.card=8:=by rw [show H'=H.map f from rfl,Finset.card_map];exact h8
  have hpl:∀i∈H',wRow S w i=0:=by
    intro j hj
    change wRow T.rotate w (e j)=0
    exact hplane _ ((hmap H j).mp hj)
  have hS:=reindex730_exact h.rotate e
  have hn:=saturated_plane_nonzero_exterior666 hS w hw H' hH' hpl
  have hB3 (j:Fin 2):(activeSlice S.rotate (Matrix.vecMulVec (t j) (b j))).card=3:=by
    rw [hBmap,Finset.card_map];exact hB j
  have hBd:Disjoint (activeSlice S.rotate (Matrix.vecMulVec (t 0) (b 0))) (activeSlice S.rotate (Matrix.vecMulVec (t 1) (b 1))):=by
    rw [hBmap,hBmap]
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact Finset.disjoint_left.mp hBdisj ((hmap _ i).mp hi) ((hmap _ i).mp hj)
  have hF:activeSlice S.rotate (Matrix.vecMulVec (t 0) (b 0))⊆Finset.univ\H':=by
    intro i hi
    rw [hBmap] at hi
    have hbI:=hBinside ((hmap _ i).mp hi)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hh=>Finset.disjoint_left.mp hdisj ((hmap H i).mp hh) hbI⟩
  obtain ⟨i,hi⟩:=hBinter
  have hiH:e.symm i∈H':=Finset.mem_map.mpr ⟨i,(Finset.mem_inter.mp hi).2,rfl⟩
  have hiA:e.symm i∈activeSlice S.rotate (Matrix.vecMulVec (t 1) (b 1)):=by
    rw [hBmap];exact Finset.mem_map.mpr ⟨i,(Finset.mem_inter.mp hi).1,rfl⟩
  obtain ⟨a,ha,h3⟩:=arbitrary_plane8_extract730 hS w hw H' hH' hpl hn
    (t 0) (b 0) (t 1) (b 1) (ht 0) (hb 0) (ht 1) (hb 1) (hB3 0) (hB3 1) hBd hF (e.symm i) hiH hiA
  have h3':(activeSlice T.rotate (Matrix.vecMulVec a w)).card=3:=by
    change (activeSlice (reindex730 e T.rotate) (Matrix.vecMulVec a w)).card=3 at h3
    rw [reindex730_activeSlice,Finset.card_map] at h3
    exact h3
  let G:=activeSlice T.rotate (Matrix.vecMulVec a w)
  have hG:CAtom T.rotate G:=⟨h3',a,w,ha,hw,rfl⟩
  rcases hAcover G hG with h0|h1
  · have hd:Disjoint G (activeSlice T.rotate (Matrix.vecMulVec (q 1) (p 1))):=h0.symm ▸ hAdisj
    have hcross:=exact_saturated_plane8_no_cross h.rotate hI.le a (q 1) w (p 1)
      ha (hq 1) hw (hp 1) h3' (hA 1) hd H h8 hplane
    obtain ⟨j,hj⟩:=hAmeet 1
    exact Finset.disjoint_left.mp hdisj (hcross (Finset.mem_inter.mp hj).1) (Finset.mem_inter.mp hj).2
  · have hd:Disjoint G (activeSlice T.rotate (Matrix.vecMulVec (q 0) (p 0))):=h1.symm ▸ hAdisj.symm
    have hcross:=exact_saturated_plane8_no_cross h.rotate hI.le a (q 0) w (p 0)
      ha (hq 0) hw (hp 0) h3' (hA 0) hd H h8 hplane
    obtain ⟨j,hj⟩:=hAmeet 0
    exact Finset.disjoint_left.mp hdisj (hcross (Finset.mem_inter.mp hj).1) (Finset.mem_inter.mp hj).2

#print axioms companion_one_full_generic
end M3Single222
