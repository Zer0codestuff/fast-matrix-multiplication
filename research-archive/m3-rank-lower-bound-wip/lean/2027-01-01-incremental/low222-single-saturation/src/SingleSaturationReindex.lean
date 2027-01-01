import OddCompanionStationTerminal
import RawStation730

/-! Lift the verified arbitrary saturated-companion terminal from Fin 21
through a literal relabeling, preserving the original actual-atom cover. -/
open scoped Matrix BigOperators
namespace M3Single222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3Low223 M3Odd222
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}

set_option maxHeartbeats 800000 in
theorem companion_station_generic (h:T.BrentExact) (hI:Fintype.card I=21)
    (I₀ H:Finset I) (w:Fin 3→K) (hw:w≠0)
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
  let e:Fin 21≃I:=(Fintype.equivFinOfCardEq hI).symm
  let S:=reindex730 e T
  let f:=e.symm.toEmbedding
  have hmap (L:Finset I) (j:Fin 21):j∈L.map f↔e j∈L:=by
    constructor
    · intro hj
      obtain ⟨i,hi,he⟩:=Finset.mem_map.mp hj
      change e.symm i=j at he
      simpa [←he] using hi
    · intro hj
      exact Finset.mem_map.mpr ⟨e j,hj,by simp [f]⟩
  have hAmap (j:Fin 2):activeSlice S.rotate (Matrix.vecMulVec (q j) (p j))=
      (activeSlice T.rotate (Matrix.vecMulVec (q j) (p j))).map f:=
    reindex730_activeSlice e T.rotate _
  have hBmap (j:Fin 2):activeSlice S.rotate.rotate (Matrix.vecMulVec (t j) (b j))=
      (activeSlice T.rotate.rotate (Matrix.vecMulVec (t j) (b j))).map f:=
    reindex730_activeSlice e T.rotate.rotate _
  apply odd_companion_station_impossible666 (reindex730_exact h e) (I₀.map f) (H.map f) w hw
    (by simpa using h8) ?_ ?_ q p t b hq hp ht hb ?_ ?_ ?_ hBdistinct ?_ ?_ ?_
  · apply Finset.disjoint_left.mpr
    intro j hj hi
    exact Finset.disjoint_left.mp hdisj ((hmap H j).mp hj) ((hmap I₀ j).mp hi)
  · intro j hj
    change wRow T.rotate w (e j)=0
    exact hplane _ ((hmap H j).mp hj)
  · intro j;rw [hAmap,Finset.card_map];exact hA j
  · intro j;rw [hBmap,Finset.card_map];exact hB j
  · rw [hAmap,hAmap];apply Finset.disjoint_left.mpr
    intro j hj hk
    exact Finset.disjoint_left.mp hAdisj ((hmap _ j).mp hj) ((hmap _ j).mp hk)
  · intro j i hi
    rw [hBmap] at hi
    exact (hmap I₀ i).mpr (hBinside j ((hmap _ i).mp hi))
  · intro j
    obtain ⟨i,hi⟩:=hAmeet j
    refine ⟨e.symm i,Finset.mem_inter.mpr ⟨?_,?_⟩⟩
    · rw [hAmap];exact Finset.mem_map.mpr ⟨i,(Finset.mem_inter.mp hi).1,rfl⟩
    · exact Finset.mem_map.mpr ⟨i,(Finset.mem_inter.mp hi).2,rfl⟩
  · intro G hG
    change CAtom (reindex730 e T.rotate) G at hG
    obtain ⟨J,hJ,hje⟩:=reindex730_atom_backward e T.rotate G hG
    rcases hAcover J hJ with h0|h1
    · left;rw [hje,h0,hAmap]
    · right;rw [hje,h1,hAmap]

#print axioms companion_station_generic
end M3Single222
