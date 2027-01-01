import SevenBase627
/-! When the mixed old label is one of the two covered overlaps,
the exact-six nonmembership certificates also kill BOTH known
extras in the exact-seven selector. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace SevenBase627
variable {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E)

theorem covered_extras_zero (hcov:Q.M.l=E.l1∨Q.M.l=E.l2):
    S.alpha Q.test E.e=0 ∧ S.alpha Q.test E.f=0:=by
  have hlmem:Q.M.l∈({E.l1,E.l2}:Finset (Fin 21)):=by simp [hcov]
  have helper (i:Fin 21) (hi:i∈D.O) (hn:colProj730 D.q D.j0 (S.V i)≠0)
      (hNot:colProj730 D.q D.j0 (S.V Q.M.l)∉K∙colProj730 D.q D.j0 (S.V i)):
      S.alpha Q.test i=0:=by
    by_contra ht
    let j:{i // i∈P.I\P.Lmiss}:=⟨i,Q.hOsub hi⟩
    have hc:=Q.hRel j
    have hw:Q.w j≠0:=by
      intro hz
      have hh:projectedWord730 S D.q Q.p D.j0 i=0:=by simpa [j,hz] using hc
      change S.alpha Q.test i•colProj730 D.q D.j0 (S.V i)=0 at hh
      exact ht ((smul_eq_zero.mp hh).resolve_right hn)
    have hmem:projectedWord730 S D.q Q.p D.j0 Q.M.l∈K∙projectedWord730 S D.q Q.p D.j0 i:=by
      refine Submodule.mem_span_singleton.mpr ⟨(Q.w j)⁻¹,?_⟩
      change (Q.w j)⁻¹•projectedWord730 S D.q Q.p D.j0 j.val=_
      rw [hc,smul_smul,inv_mul_cancel₀ hw,one_smul]
    apply hNot
    change S.alpha Q.test Q.M.l•colProj730 D.q D.j0 (S.V Q.M.l)∈K∙(S.alpha Q.test i•colProj730 D.q D.j0 (S.V i)) at hmem
    rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ht)] at hmem
    exact (Submodule.smul_mem_iff _ Q.hMixed_alpha).mp hmem
  exact ⟨helper E.e (by rw [E.hO];simp) (E.hVLI.ne_zero 0) (E.hNot1 _ hlmem),
    helper E.f (by rw [E.hO];simp) (E.hVLI.ne_zero 1) (E.hNot2 _ hlmem)⟩

theorem covered_other_zero (i:Fin 21) (hi:i∈({E.l1,E.l2}:Finset (Fin 21))) (hne:i≠Q.M.l):
    S.alpha Q.test i=0:=by
  have hiL:i∈P.Lmiss:=by
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact E.hl1
    · exact Finset.mem_singleton.mp hi ▸ E.hl2
  have hneProj:colProj730 D.q D.j0 (S.V i)≠0:=by
    intro hz;exact E.hNot1 i hi (by rw [hz];exact Submodule.zero_mem _)
  have hzero:=Q.hOld i hiL hne
  change S.alpha Q.test i•colProj730 D.q D.j0 (S.V i)=0 at hzero
  exact (smul_eq_zero.mp hzero).resolve_right hneProj

theorem covered_support (h:S.BrentExact) (hcov:Q.M.l=E.l1∨Q.M.l=E.l2):
    Q.G=insert P.X (insert Q.M.l (Q.solo∪Q.cut))∧Q.G.card=5:=by
  classical
  obtain ⟨hE,hF⟩:=Q.covered_extras_zero hcov
  have hq:D.q≠0:=fun hz=>D.hq (congrFun hz D.j0)
  let H:=insert P.X (insert Q.M.l (Q.solo∪Q.cut))
  have hs:Q.G⊆H:=by
    intro i hi
    have hα:S.alpha Q.test i≠0:=by simpa only [G,activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,MatrixTape.alpha] using hi
    by_cases hX:i=P.X
    · simp [H,hX]
    by_cases hl:i=Q.M.l
    · simp [H,hl]
    by_cases hL:i∈P.Lmiss
    · have hnot:i∉({E.l1,E.l2}:Finset (Fin 21)):=fun hm=>hα (Q.covered_other_zero i hm hl)
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hL,hnot⟩)))
    · have hiO:i∈P.I\P.Lmiss:=by
        by_contra! hno
        apply hα (Q.hs i ?_)
        intro hm
        rcases Finset.mem_insert.mp hm with he|hm
        · exact hX he
        · rcases Finset.mem_union.mp hm with hm|hm
          · exact hL hm
          · exact hno hm
      have hiD:i∉D.O:=by
        intro hm;rw [E.hO] at hm
        rcases Finset.mem_insert.mp hm with rfl|hm
        · exact hα hE
        · exact hα (Finset.mem_singleton.mp hm ▸ hF)
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hiO,hiD⟩)))
  have hlo:3≤Q.G.card:=rankOne_support_mass h.rotate D.q Q.p hq Q.hp
  have hNo3:Q.G.card≠3:=P.selector_not_atom D.q Q.p hq Q.hp Q.hx
  have hNo4:Q.G.card≠4:=exact_noSupportFour h.rotate (by simp) D.q Q.p hq Q.hp
  have hh:=Finset.card_le_card hs
  have h1:=Finset.card_insert_le P.X (insert Q.M.l (Q.solo∪Q.cut))
  have h2:=Finset.card_insert_le Q.M.l (Q.solo∪Q.cut)
  have h3:=Finset.card_union_le Q.solo Q.cut
  rw [Q.solo_card,Q.cut_card] at h3
  have hH:H.card≤5:=by dsimp [H];omega
  have hG:Q.G.card=5:=by omega
  exact ⟨Finset.eq_of_subset_of_card_le hs (by omega),hG⟩

end SevenBase627
#print axioms SevenBase627.covered_extras_zero
#print axioms SevenBase627.covered_other_zero
#print axioms SevenBase627.covered_support
end M3Low627
