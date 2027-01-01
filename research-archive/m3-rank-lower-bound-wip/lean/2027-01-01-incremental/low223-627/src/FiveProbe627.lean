import FiveChart627
/-! Pair of nonzero separating probes with exactly one-step
growth, now on the common exterior of either paired 627 plane. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

structure FiveProbe627 (S:Tape730 (K:=K)) (r:Vec3 K) (G:Finset (Fin 21)) where
  x:Vec3 K
  y:Vec3 K
  ux:∀j:{i // i∈G},S.gamma (Matrix.vecMulVec x r) j≠0
  uy:∀j:{i // i∈G},S.gamma (Matrix.vecMulVec y r) j≠0
  sep:∀i j:{k // k∈G},S.gamma (Matrix.vecMulVec y r) i/S.gamma (Matrix.vecMulVec x r) i=
    S.gamma (Matrix.vecMulVec y r) j/S.gamma (Matrix.vecMulVec x r) j→wRow S r i∈K∙wRow S r j
  rank5:Module.finrank K (exteriorBeta S r G).range=5
  rank6:Module.finrank K (exteriorRelations S G)=6
  growth:probeCode S r G x⊔probeCode S r G y=exteriorRelations S G

theorem FiveData627.probes {S:Tape730 (K:=K)} {P:PlaneIncidence627 S}
    (D:FiveData627 P) (h:S.BrentExact) (he:P.I=P.I5):
    Nonempty (FiveProbe627 S P.r ((Finset.univ\P.I5)\P.L)):=by
  classical
  have h5:P.I.card=5:=he ▸ P.h5
  have hLJ:P.L⊆Finset.univ\P.I:=by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hiI=>Finset.disjoint_left.mp P.old_disjoint hi hiI⟩
  obtain ⟨x,y,hx,hy,hsep,h5',h6,hgrow⟩:=exact_five_probe_growth730 h P.a P.r P.ha P.hr
    P.I P.L h5 P.hplane P.hn P.hL P.h3 hLJ (P.hRank h (by omega)) P.X P.hX P.hXJ
    (D.noSelector h he) (P.old_shared_zero he)
  refine ⟨⟨x,y,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals rw [←he]
  · exact hx
  · exact hy
  · exact hsep
  · exact h5'
  · exact h6
  · exact hgrow

theorem ratio_fibre627 {S:Tape730 (K:=K)} (h:S.BrentExact) (r:Vec3 K) (hr:r≠0)
    (I₀ G:Finset (Fin 21)) (h5:I₀.card=5)
    (hplane:I₀=plane730 S r) (hd:Disjoint G I₀)
    (P:FiveProbe627 S r G) (l:K):
    Nat.card {i:{j // j∈G} // S.gamma (Matrix.vecMulVec P.y r) i/
        S.gamma (Matrix.vecMulVec P.x r) i=l}≤8:=by
  classical
  let t:{i // i∈G}→K:=fun j=>S.gamma (Matrix.vecMulVec P.y r) j/S.gamma (Matrix.vecMulVec P.x r) j
  let H:=groupLabels G t l
  change Nat.card {i // t i=l}≤8
  rw [←groupLabels_card G t l]
  by_cases hn:H.Nonempty
  · obtain ⟨i,hi⟩:=hn
    let j:{i // i∈G}:=⟨i,groupLabels_subset _ _ _ hi⟩
    have he:t j=l:=(groupLabels_mem_iff G t l j).mp hi
    have hw:wRow S r i≠0:=by
      intro hz
      have hh:i∈I₀:=by rw [hplane,mem_plane730];exact hz
      exact Finset.disjoint_left.mp hd j.property hh
    have hd':Disjoint H I₀:=Finset.disjoint_left.mpr (fun k hk hm=>
      Finset.disjoint_left.mp hd (groupLabels_subset _ _ _ hk) hm)
    have hcap:=exact_thin_row_capacity h (by simp) r (wRow S r i) hr hw (H∪I₀) (by
      intro k hk
      rcases Finset.mem_union.mp hk with hk|hk
      · let z:{i // i∈G}:=⟨k,groupLabels_subset _ _ _ hk⟩
        exact P.sep z j (((groupLabels_mem_iff G t l z).mp hk).trans he.symm)
      · have hh:wRow S r k=0:=by rw [hplane,mem_plane730] at hk;exact hk
        rw [hh];exact Submodule.zero_mem _)
    rw [Finset.card_union_of_disjoint hd',h5] at hcap
    exact Nat.le_of_add_le_add_right (show H.card+5≤8+5 by omega)
  · have hh:H=∅:=Finset.not_nonempty_iff_eq_empty.mp hn
    rw [show groupLabels G t l=H from rfl,hh,Finset.card_empty]
    omega

#print axioms FiveData627.probes
#print axioms ratio_fibre627
end M3Low627
