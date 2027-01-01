import RegularAtomFiveOverlap
/-! In a tape with at most one actual station, a physical two-plane
containing that station cannot be supported on six labels. Only one
coordinate cancellation is needed; no pencil classification or
term rebase. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem station_supported_six_proportional
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I≤21)
    (hAtoms:(cAtoms T).card≤1) (a s:Fin 3→K) (ha:a≠0) (hs:s≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3) (H:Finset I) (hH:H.card≤6)
    (hJ:activeSlice T (Matrix.vecMulVec a s)⊆H) (C:Matrix (Fin 3) (Fin 3) K)
    (hC:∀ i∉H,T.gamma C i=0):C∈K∙Matrix.vecMulVec a s:=by
  classical
  by_contra hn
  let Cs:=Matrix.vecMulVec a s
  let J:=activeSlice T Cs
  obtain ⟨j,hj⟩:=(Finset.card_pos.mp (show 0<J.card by change J.card=3 at h3;omega))
  have hj0:T.gamma Cs j≠0:=(Finset.mem_filter.mp hj).2
  let t:=T.gamma C j/T.gamma Cs j
  let D:=C-t•Cs
  let G:=activeSlice T D
  have hD:D∉K∙Cs:=by
    intro hD
    apply hn
    change C∈K∙Cs
    have he:C=D+t•Cs:=by dsimp [D];abel
    rw [he]
    exact Submodule.add_mem _ hD (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self Cs))
  have hD0:D≠0:=fun hz=>hD (hz.symm ▸ Submodule.zero_mem _)
  have hDsub:G⊆H.erase j:=by
    intro i hI
    have hgamma:T.gamma D i≠0:=(Finset.mem_filter.mp hI).2
    apply Finset.mem_erase.mpr
    refine ⟨?_,?_⟩
    · intro he
      subst i
      apply hgamma
      change T.gammaLin (C-t•Cs) j=0
      rw [map_sub,map_smul]
      change T.gamma C j-t*T.gamma Cs j=0
      dsimp [t]
      rw [div_mul_cancel₀ _ hj0,sub_self]
    · by_contra hN
      apply hgamma
      have hz:T.gamma Cs i=0:=by
        by_contra he
        exact hN (hJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
      change T.gammaLin (C-t•Cs) i=0
      rw [map_sub,map_smul]
      change T.gamma C i-t*T.gamma Cs i=0
      rw [hC i hN,hz,mul_zero,sub_zero]
  have hG5:G.card≤5:=by
    have hd:=Finset.card_le_card hDsub
    rw [Finset.card_erase_of_mem (hJ hj)] at hd
    omega
  have hrank:=native_slice_support_rank h D
  change 3*Module.finrank K D.mulVecLin.range≤G.card at hrank
  obtain ⟨b,r,hb,hr,heD⟩:=matrix_outer_of_range_le_one D hD0 (by omega)
  have hGG:G=activeSlice T (Matrix.vecMulVec b r):=by dsimp [G];rw [heD]
  have hmass:=rankOne_support_mass h b r hb hr
  rw [←hGG,Fintype.card_fin] at hmass
  have hn4: G.card≠4:=by rw [hGG];exact (noSupportFour_all_actual_fin3 h hi).1 b r hb hr
  by_cases hDG:G.card=3
  · have hA:CAtom T J:=⟨h3,a,s,ha,hs,rfl⟩
    have hB:CAtom T G:=⟨hDG,b,r,hb,hr,hGG.symm⟩
    have he:G=J:=by
      by_contra hn'
      have hsub:({G,J}:Finset (Finset I))⊆cAtoms T:=by
        intro L hL
        rcases Finset.mem_insert.mp hL with he|he
        · simpa [he] using hB
        · have he':L=J:=Finset.mem_singleton.mp he
          simpa [he'] using hA
      have hcard:=Finset.card_le_card hsub
      simp [hn'] at hcard
      omega
    apply hD
    apply supported_on_atom_proportional h a s ha hs (by simp) h3 D
    intro i hi'
    by_contra hz
    apply hi'
    change i∈J
    rw [←he]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
  · have h5:G.card=5:=by omega
    have hUnion:J∪G⊆H:=Finset.union_subset hJ (hDsub.trans (Finset.erase_subset _ _))
    have hcard:=Finset.card_le_card hUnion
    have hdim:=Finset.card_union_add_card_inter J G
    change J.card=3 at h3
    have hMeet:2≤(J∩G).card:=by omega
    apply support_five_old_atom_overlap_impossible h hi a s b r ha hs hb hr h3 (hGG ▸ h5)
      (by rwa [←hGG])
    rwa [←heD]

#print axioms station_supported_six_proportional
end M3Atoms
