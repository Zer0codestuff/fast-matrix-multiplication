import PlaneSixCompanionTerminal730
/-! Unconditional exact-six plane exclusion given the audited
local incidence and the independent isolated-selector obstruction. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem exact_six_exclusion730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (a r t b t' b':(Fin 3→K)) (ha:a≠0) (hr:r≠0) (ht:t≠0) (hb:b≠0) (ht':t'≠0) (hb':b'≠0)
    (I₀ L Lmiss:Finset (Fin 21)) (h6:I₀.card=6)
    (hplane:∀i∈I₀,wRow T r i=0)
    (hn:∀i∈Finset.univ\I₀,wRow T r i≠0)
    (hL:activeSlice T (Matrix.vecMulVec a r)=L) (h3:L.card=3)
    (hmiss:activeSlice T.rotate.rotate (Matrix.vecMulVec t b)=Lmiss) (hmiss3:Lmiss.card=3)
    (hsub:Lmiss⊆I₀) (horth:dotProduct r t=0)
    (hOnly:∀H⊆I₀,CAtom T.rotate.rotate H→H=Lmiss)
    (hother3:(activeSlice T.rotate.rotate (Matrix.vecMulVec t' b')).card=3)
    (hdisj:Disjoint (activeSlice T.rotate.rotate (Matrix.vecMulVec t b)) (activeSlice T.rotate.rotate (Matrix.vecMulVec t' b')))
    (i:Fin 21) (hi:i∈L) (hiOther:i∈activeSlice T.rotate.rotate (Matrix.vecMulVec t' b'))
    (X:Fin 21) (hX:X∈L) (hXJ:X∈Finset.univ\I₀)
    (hNoSel:∀q p:(Fin 3→K),q≠0→p≠0→T.alpha (Matrix.vecMulVec q p) X=1→
      (∀i∉I₀,i≠X→T.alpha (Matrix.vecMulVec q p) i=0)→False)
    (C0 C1 C2:Finset (Fin 21))
    (hC:∀L,CAtom T.rotate L→L=C0∨L=C1∨L=C2)
    (a0 r0:(Fin 3→K)) (ha0:a0≠0) (hr0:r0≠0)
    (hC0:activeSlice T.rotate (Matrix.vecMulVec a0 r0)=C0) (hC03:C0.card=3)
    (h02:Disjoint C2 C0)
    (j0 j1 k:Fin 21) (hj0:j0∈C0) (hj0L:j0∈L)
    (hj1:j1∈C1) (hj1L:j1∈L) (hk:k∈C0) (hkI:k∈I₀):False:=by
  classical
  have hRank:=plane_small_projected_rank730 h r t b hr ht hb I₀ Lmiss h6.le hmiss hmiss3 hsub horth hOnly
  have hrow:∀i∈L,T.V i∈rowOnlyBank (K∙r):=by
    intro i hi
    exact rankOne_support3_transpose_bank h a r ha hr (by simp) (by rwa [hL]) i (by rwa [hL])
  rcases plane_six_probe_hyperplane730 h r hr I₀ L h6 hplane hn hRank hrow X hX hXJ with hs|hp
  · obtain ⟨q,p,hq,hp,hx,hs⟩:=hs
    exact hNoSel q p hq hp hx hs
  · obtain ⟨x,y,hxy⟩:=hp
    obtain ⟨H,K',w,hw,h7,h5,hH,hK,hcomp,hW,hKrank⟩:=
      exact_six_partition730 h a r ha hr I₀ L h6 hplane hn hL h3 hRank X hX hXJ x y hxy
    let G:=(Finset.univ\I₀)\H
    obtain ⟨h8,hplane',hn'⟩:=high_group_companion730 h r w hr hw I₀ H L K' h6 hplane hH h7 h3 hcomp hW hKrank
    have hF:activeSlice T.rotate.rotate (Matrix.vecMulVec t b)⊆Finset.univ\G:=by
      intro j hj
      have hh:j∈I₀:=hsub (hmiss▸hj)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun he=>(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).2 hh⟩
    have hG:L⊆G:=by
      change L⊆(Finset.univ\I₀)\H
      rw [hcomp]
      exact Finset.subset_union_left
    have hkG:k∉G:=fun hm=>(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hm).1).2 hkI
    exact companion_octa_cross_impossible730 h.rotate w hw G h8 hplane' hn'
      t b t' b' ht hb ht' hb' (by rwa [hmiss]) hother3 hdisj hF i (hG hi) hiOther
      C0 C1 C2 hC a0 r0 ha0 hr0 hC0 hC03 h02 j0 j1 k hj0 (hG hj0L) hj1 (hG hj1L) hk hkG

#print axioms exact_six_exclusion730
end M3Low223
