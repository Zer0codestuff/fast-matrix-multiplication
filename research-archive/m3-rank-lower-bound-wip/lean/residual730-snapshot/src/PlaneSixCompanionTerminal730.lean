import ArbitraryPlaneExtract730
import PlaneSixCompanion730
/-! The companion saturated octad cannot contain a crossing of
each of two old C atoms and miss one of their labels. Extraction
forces the third old C atom, then the ordinary no-crossing lemma. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem companion_octa_cross_impossible730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (w:(Fin 3→K)) (hw:w≠0) (G:Finset (Fin 21)) (h8:G.card=8)
    (hplane:∀i∈G,wRow T w i=0)
    (hn:∀i∈Finset.univ\G,wRow T w i≠0)
    (q p q' p':(Fin 3→K)) (hq:q≠0) (hp:p≠0) (hq':q'≠0) (hp':p'≠0)
    (hA:(activeSlice T.rotate (Matrix.vecMulVec q p)).card=3)
    (hA':(activeSlice T.rotate (Matrix.vecMulVec q' p')).card=3)
    (hdisj:Disjoint (activeSlice T.rotate (Matrix.vecMulVec q p)) (activeSlice T.rotate (Matrix.vecMulVec q' p')))
    (hF:activeSlice T.rotate (Matrix.vecMulVec q p)⊆Finset.univ\G)
    (i:Fin 21) (hi:i∈G) (hiA:i∈activeSlice T.rotate (Matrix.vecMulVec q' p'))
    (C0 C1 C2:Finset (Fin 21))
    (hC:∀L,CAtom T L→L=C0∨L=C1∨L=C2)
    (a0 r0:(Fin 3→K)) (ha0:a0≠0) (hr0:r0≠0)
    (hC0:activeSlice T (Matrix.vecMulVec a0 r0)=C0) (h3:C0.card=3)
    (h02:Disjoint C2 C0)
    (j0 j1 k:Fin 21) (hj0:j0∈C0) (hj0G:j0∈G)
    (hj1:j1∈C1) (hj1G:j1∈G) (hk:k∈C0) (hkG:k∉G):False:=by
  obtain ⟨a,ha,ha3⟩:=arbitrary_plane8_extract730 h w hw G h8 hplane hn q p q' p' hq hp hq' hp' hA hA' hdisj hF i hi hiA
  let L:=activeSlice T (Matrix.vecMulVec a w)
  have hL:CAtom T L:=⟨ha3,a,w,ha,hw,rfl⟩
  have hnot (j:Fin 21) (hj:j∈G):j∉L:=by
    intro he
    have hh:T.gamma (Matrix.vecMulVec a w) j≠0:=by simpa [L,activeSlice] using he
    exact hh (by rw [gamma_outer_wRow,hplane j hj,zero_dotProduct])
  have hC2:L=C2:=by
    rcases hC L hL with he|he|he
    · exact False.elim (hnot j0 hj0G (he.symm▸hj0))
    · exact False.elim (hnot j1 hj1G (he.symm▸hj1))
    · exact he
  have hdis:Disjoint L C0:=hC2.symm▸h02
  have hcross:=exact_saturated_plane8_no_cross h (by simp) a a0 w r0 ha ha0 hw hr0 ha3 (by rwa [hC0])
    (by rwa [hC0]) G h8 hplane (show k∈activeSlice T (Matrix.vecMulVec a0 r0) by rwa [hC0])
  exact hkG hcross

#print axioms companion_octa_cross_impossible730
end M3Low223
