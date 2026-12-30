import NativeFourMixed
import DoubleBankTape
/-! Complete native f4≥11, and f+7 for f≥4 over an algebraically closed
field, with all physical aggregate cases discharged. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem supported_transpose {T : MatrixTape K P Q S I}
    (E : Submodule K (Matrix P S K)) (G : Finset I) (hE : supported T G E) :
    supported T.reverse.rotate G (E.map (Matrix.transposeLinearEquiv P S K K).toLinearMap) := by
  intro C hC i hi
  obtain ⟨C',hC',rfl⟩ := Submodule.mem_map.mp hC
  change T.reverse.rotate.gamma C'.transpose i=0
  rw [transpose_gamma]
  exact hE C' hC' i hi

theorem rowAggregate_transposed (E : Submodule K (Matrix P S K)) :
    rowAggregate (E.map (Matrix.transposeLinearEquiv P S K K).toLinearMap) =
      colAggregate E := by
  unfold rowAggregate
  congr 1
  ext C
  constructor
  · rintro ⟨D,⟨C',hC',rfl⟩,rfl⟩
    simpa using hC'
  · intro hC
    exact ⟨C.transpose,⟨C,hC,rfl⟩,Matrix.transpose_transpose C⟩

theorem native_four [Nonempty Q]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (G : Finset I) (E : Submodule K (Matrix P S K)) (hE : supported T G E)
    (h4 : Module.finrank K E=4) : 11≤G.card := by
  have hcmax := Submodule.finrank_le (colAggregate E)
  rw [Module.finrank_fintype_fun_eq_card,hp] at hcmax
  have hrmax := Submodule.finrank_le (rowAggregate E)
  rw [Module.finrank_fintype_fun_eq_card,hs] at hrmax
  have hcmin : 2≤Module.finrank K (colAggregate E) := by
    have hh := Submodule.finrank_mono (show E≤columnBank (Q := S) (colAggregate E) from
      fun C hC => (test_le_doubleBank E hC).1)
    rw [columnBank_finrank,hs,h4] at hh
    omega
  have hrmin : 2≤Module.finrank K (rowAggregate E) := by
    have hh := Submodule.finrank_mono (test_le_rowOnlyBank E)
    rw [rowOnlyBank_finrank,hp,h4] at hh
    omega
  by_cases hc : Module.finrank K (colAggregate E)=3
  · by_cases hr : Module.finrank K (rowAggregate E)=3
    · exact native_four_full_aggregate h hp hq hs G E hE h4 hc hr
    · exact native_four_mixed_aggregate h hp hq hs G E hE h4 hc (by omega)
  · by_cases hr : Module.finrank K (rowAggregate E)=3
    · let E' := E.map (Matrix.transposeLinearEquiv P S K K).toLinearMap
      have hE' := supported_transpose E G hE
      have hd := (Submodule.equivMapOfInjective _
        (Matrix.transposeLinearEquiv P S K K).injective E).finrank_eq
      change Module.finrank K E=Module.finrank K E' at hd
      have hd' : Module.finrank K E'=4 := hd.symm.trans h4
      have hc' : Module.finrank K (colAggregate E')=3 := hr
      have hr' : Module.finrank K (rowAggregate E')=2 := by
        change Module.finrank K (rowAggregate (E.map (Matrix.transposeLinearEquiv P S K K).toLinearMap))=2
        rw [rowAggregate_transposed]
        omega
      exact native_four_mixed_aggregate h.reverse.rotate hs hq hp G E' hE' hd' hc' hr'
    · have hc2 : Module.finrank K (colAggregate E)=2 := by omega
      have hr2 : Module.finrank K (rowAggregate E)=2 := by omega
      have hL := doubleBank_finrank_two_left (colAggregate E) (rowAggregate E) hc2
      rw [hr2] at hL
      have he : E = doubleBank (colAggregate E) (rowAggregate E) :=
        Submodule.eq_of_le_of_finrank_le (test_le_doubleBank E) (by omega)
      exact full_doubleBank_support h hq G _ _ hc2 hr2 (he ▸ hE)

/-- Reduce a native test dimension by one while deleting a real nonzero
coefficient label. -/
theorem native_test_delete_one [Nonempty Q] [DecidableEq I]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (E : Submodule K (Matrix P S K)) (hE : supported T G E)
    (hn : E≠⊥) :
    ∃ (i : I) (E' : Submodule K (Matrix P S K)),
      i∈G ∧ E'≤E ∧ supported T (G.erase i) E' ∧
      Module.finrank K E'+1=Module.finrank K E := by
  classical
  obtain ⟨C,hC,hC0⟩ := (Submodule.ne_bot_iff _).mp hn
  have hnC : T.gammaLin C≠0 := by
    intro he
    apply hC0
    exact h.gammaLin_injective (he.trans T.gammaLin.map_zero.symm)
  obtain ⟨i,hi⟩ := M3Pointcap.exists_nonzero_coord hnC
  have hiG : i∈G := by
    by_contra he
    exact hi (hE C hC i he)
  have hfi : coeffForm T E i≠0 := by
    intro he
    exact hi (LinearMap.congr_fun he ⟨C,hC⟩)
  let E' := (coeffForm T E i).ker.map E.subtype
  refine ⟨i,E',hiG,?_,?_,?_⟩
  · rintro C ⟨v,hv,rfl⟩; exact v.property
  · intro M hM j hj
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hM
    by_cases he : j=i
    · subst j; exact LinearMap.mem_ker.mp hv
    · exact hE v.val v.property j (fun hG => hj (Finset.mem_erase.mpr ⟨he,hG⟩))
  · have hh := nonzeroForm_ker_finrank (coeffForm T E i) hfi
    have hm := (Submodule.equivMapOfInjective E.subtype Subtype.val_injective
      (coeffForm T E i).ker).finrank_eq
    change Module.finrank K (coeffForm T E i).ker=Module.finrank K E' at hm
    omega

theorem native_f_ge_four [Nonempty Q]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (G : Finset I) (E : Submodule K (Matrix P S K)) (hE : supported T G E)
    (hd : 4≤Module.finrank K E) :
    Module.finrank K E+7≤G.card := by
  classical
  have aux : ∀ n : ℕ,∀ G E, supported T G E →
      Module.finrank K E=n → 4≤n → n+7≤G.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro G E hE hn h4
      by_cases he : n=4
      · have h11 := native_four h hp hq hs G E hE (hn.trans he)
        omega
      · have hnon : E≠⊥ := by intro he; rw [he,finrank_bot] at hn; omega
        obtain ⟨i,E',hi,_,hE',hd⟩ := native_test_delete_one h G E hE hnon
        have hh := ih (Module.finrank K E') (by omega) (G.erase i) E' hE' rfl (by omega)
        rw [Finset.card_erase_of_mem hi] at hh
        omega
  exact aux _ G E hE rfl hd

#print axioms native_four
#print axioms native_test_delete_one
#print axioms native_f_ge_four
end M3Native
