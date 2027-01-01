import FiveChart627
import SelectorThreeOutside730
/-! In 627 the exterior solo direction is outside the physical plane
of the two old A′ axes. The two projected V extras are independent,
and both old overlapping V factors avoid either projected extra line.
The third extra can be arbitrary, including an assigned solo. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K]

structure SixData627 {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} (D:FiveData627 P) where
  e:Fin 21
  f:Fin 21
  l1:Fin 21
  l2:Fin 21
  hef:e≠f
  hO:D.O={e,f}
  hl1:l1∈P.Lmiss
  hl2:l2∈P.Lmiss
  hlne:l1≠l2
  heC0:e∈P.C0
  hfC1:f∈P.C1
  hl1C0:l1∈P.C0
  hl2C1:l2∈P.C1
  hC0_overlap:∀l∈P.Lmiss,l∈P.C0→l=l1
  hC1_overlap:∀l∈P.Lmiss,l∈P.C1→l=l2
  hne1:e≠l1
  hne2:f≠l2
  hVLI:LinearIndependent K (![colProj730 D.q D.j0 (S.V e),colProj730 D.q D.j0 (S.V f)]:Fin 2→M3Low223.Mat3 (K:=K))
  hNot1:∀l∈({l1,l2}:Finset (Fin 21)),colProj730 D.q D.j0 (S.V l)∉K∙colProj730 D.q D.j0 (S.V e)
  hNot2:∀l∈({l1,l2}:Finset (Fin 21)),colProj730 D.q D.j0 (S.V l)∉K∙colProj730 D.q D.j0 (S.V f)

theorem SixData627.projected_W_pair {S:Tape730 (K:=K)} {P:PlaneIncidence627 S}
    {D:FiveData627 P} (E:SixData627 D):
    LinearIndependent K (![colProj730 P.t D.k0 (S.W E.e),colProj730 P.t D.k0 (S.W E.f)]:Fin 2→M3Low223.Mat3 (K:=K)):=by
  let j:Fin 2→{i // i∈D.O}:=
    ![⟨E.e,by rw [E.hO];simp⟩,⟨E.f,by rw [E.hO];simp⟩]
  have hj:Function.Injective j:=by
    intro x y he
    fin_cases x <;> fin_cases y <;> first | rfl | exact False.elim (E.hef (congrArg Subtype.val he)) | exact False.elim (E.hef (congrArg Subtype.val he).symm)
  have hli:=D.hWLI.comp j hj
  convert hli using 1
  funext i;fin_cases i <;> rfl

theorem SixData627.noSelector {S:Tape730 (K:=K)} {P:PlaneIncidence627 S}
    {D:FiveData627 P} (E:SixData627 D) [IsAlgClosed K] (h:S.BrentExact) (h6:P.I.card=6)
    (q0 p0:Vec3 K) (hq0:q0≠0) (hp0:p0≠0) (hα:S.alpha (Matrix.vecMulVec q0 p0) P.X=1)
    (hs:∀i∉P.I,i≠P.X→S.alpha (Matrix.vecMulVec q0 p0) i=0):False:=by
  classical
  have hc:(P.I\P.I5).card=1:=by rw [Finset.card_sdiff_of_subset P.hsub_I5,h6,P.h5]
  obtain ⟨k,hk⟩:=Finset.card_eq_one.mp hc
  have hm:k∈P.I\P.I5:=by rw [hk];simp
  have hkI:k∈P.I:=(Finset.mem_sdiff.mp hm).1
  have hk5:k∉P.I5:=(Finset.mem_sdiff.mp hm).2
  have hI:P.I=insert k P.I5:=by
    rw [←Finset.union_sdiff_of_subset P.hsub_I5,hk,Finset.union_singleton]
  have heI:E.e∈P.I5:=by rw [D.hO,E.hO];simp
  have hfI:E.f∈P.I5:=by rw [D.hO,E.hO];simp
  have hek:E.e≠k:=fun he=>hk5 (he▸heI)
  have hfk:E.f≠k:=fun he=>hk5 (he▸hfI)
  have hd:Disjoint P.Lmiss ({E.e,E.f,k}:Finset (Fin 21)):=by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp at hj
    rcases hj with rfl|rfl|rfl
    · exact Finset.disjoint_left.mp D.hdis hi (by rw [E.hO];simp)
    · exact Finset.disjoint_left.mp D.hdis hi (by rw [E.hO];simp)
    · exact hk5 (P.hsub hi)
  have hq:D.q≠0:=fun hz=>D.hq (congrFun hz D.j0)
  obtain ⟨p,hp,hx,hzero⟩:=normalize_exterior_selector730 h P.a P.r D.q
    P.ha P.hr hq P.I P.hplane P.X (P.hL.symm▸P.hX) D.hVX q0 p0 hq0 hp0 hα hs
  have hX:S.V P.X∈pointBank D.q:=by rw [D.hVX];exact pointBank_outer730 _ _
  have hsup:∀i∉insert P.X (P.Lmiss∪{E.e,E.f,k}),S.alpha (Matrix.vecMulVec D.q p) i=0:=by
    intro i hi
    apply hzero i
    · rw [hI,D.hO,E.hO]
      intro hm;apply hi
      simp at hm ⊢
      tauto
    · intro he;exact hi (he.symm▸Finset.mem_insert_self _ _)
  exact projected_three_outside_exclusion730 h D.q p P.t P.b D.j0 D.k0 P.Lmiss
    E.e E.f k P.X E.l1 E.l2 E.hef hek hfk E.hl1 E.hl2 E.hlne hd D.hq hq hp hX hsup
    P.ht P.hb D.ht P.hmiss P.hmiss3 E.hVLI E.projected_W_pair E.hNot1 E.hNot2
    (P.selector_not_atom D.q p hq hp hx)

#print axioms SixData627.projected_W_pair
#print axioms SixData627.noSelector
end M3Low627
