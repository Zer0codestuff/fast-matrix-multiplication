import RegularI4Q5Projection
/-! Four omitted labels consist of one old station and one extra.
No nonzero opposite tester can be supported entirely there: native
rank forces rank one, the no-four theorem forces an actual opposite
atom, and opposite intersection at most one leaves only two slots. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem native_slice_support_rank
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (C:Matrix (Fin 3) (Fin 3) K) :
    3*Module.finrank K C.mulVecLin.range≤(activeSlice T C).card:=by
  let G:=activeSlice T C
  have hle:(mulLeftLin (Q:=Fin 3) C).range≤activeU T G:=by
    rintro _ ⟨B,rfl⟩
    change C*B∈activeU T G
    rw [←h.mul_cycleCB C B]
    apply Submodule.sum_mem
    intro i hi
    by_cases hI:i∈G
    · exact Submodule.smul_mem _ _ (activeU_mem T G i hI)
    · have hγ:T.gamma C i=0:=by simpa [G,activeSlice] using hI
      simp [hγ]
  have hd:=Submodule.finrank_mono hle
  rw [mulLeftLin_finrank,Fintype.card_fin] at hd
  exact hd.trans (activeU_finrank_le T G)

theorem matrix_outer_of_range_le_one (C:Matrix (Fin 3) (Fin 3) K) (hC:C≠0)
    (hd:Module.finrank K C.mulVecLin.range≤1) : ∃ a s:Fin 3→K,a≠0∧s≠0∧C=Matrix.vecMulVec a s:=by
  have hne:C.mulVecLin.range≠⊥:=by
    intro hz;apply hC;apply Matrix.mulVecLin_injective;exact (LinearMap.range_eq_bot.mp hz).trans (by simp)
  have hd1:Module.finrank K C.mulVecLin.range=1:=by
    by_contra hn;exact hne (Submodule.finrank_eq_zero.mp (by omega))
  obtain ⟨a,ha,ha0⟩:=(Submodule.ne_bot_iff _).mp hne
  have hEq:K∙a=C.mulVecLin.range:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ha) (by rw [finrank_span_singleton ha0,hd1])
  have hBank:C∈pointBank a:=by
    intro q
    rw [hEq]
    refine ⟨Pi.single q 1,?_⟩
    simp [Matrix.mulVecLin_apply,Matrix.mulVec_single_one,Matrix.col_apply]
    rfl
  obtain ⟨s,hs⟩:=pointBank_outer_exists a C hBank
  exact ⟨a,s,ha0,fun hz=>hC (by rw [hs,hz,Matrix.vecMulVec_zero]),hs⟩

def retainedAlphaLin (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I) :
    Matrix (Fin 3) (Fin 3) K→ₗ[K](G→K):=(supportRestrict G).comp T.alphaLin

theorem I4_retained_alpha_injective
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (a s:Fin 3→K) (ha:a≠0) (hs:s≠0) (G:Finset I) (hG:(Gᶜ).card=4)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ) : Function.Injective (retainedAlphaLin T G) :=by
  classical
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro A hA
  by_contra hA0
  let J:=activeSlice T.rotate A
  let J0:=activeSlice T (Matrix.vecMulVec a s)
  have hJ:J⊆Gᶜ:=by
    intro i hi
    apply Finset.mem_compl.mpr
    intro hin
    have hz:=congrFun (LinearMap.mem_ker.mp hA) ⟨i,hin⟩
    exact (Finset.mem_filter.mp hi).2 hz
  have hJcard:J.card≤4:=(Finset.card_le_card hJ).trans_eq hG
  have hd:=native_slice_support_rank h.rotate A
  change 3*Module.finrank K A.mulVecLin.range≤J.card at hd
  obtain ⟨q,p,hq,hp,hAp⟩:=matrix_outer_of_range_le_one A hA0 (by omega)
  have hJ3:J.card=3:=by
    have hmass:=rankOne_support_mass h.rotate q p hq hp
    rw [←hAp,Fintype.card_fin] at hmass
    change 3≤J.card at hmass
    have hnot:= (noSupportFour_all_actual_fin3 h hI).2.1 q p hq hp
    rw [←hAp] at hnot
    change J.card≠4 at hnot
    omega
  have hAtom:CAtom T.rotate J:=⟨hJ3,q,p,hq,hp,hAp ▸ rfl⟩
  have hOld:CAtom T J0:=⟨h3,a,s,ha,hs,rfl⟩
  have hInt:=opposite_atom_inter_card_le_one h (by simp) (by simp) hOld hAtom
  have hUnion:J0∪J⊆Gᶜ:=Finset.union_subset hsub hJ
  have hcards:=Finset.card_union_add_card_inter J0 J
  have hc:=Finset.card_le_card hUnion
  change J0.card=3 at h3
  omega

#print axioms native_slice_support_rank
#print axioms matrix_outer_of_range_le_one
#print axioms I4_retained_alpha_injective
end M3Atoms
