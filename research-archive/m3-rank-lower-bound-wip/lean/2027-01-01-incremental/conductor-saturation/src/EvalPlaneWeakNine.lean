import GenericEvalPlaneOpen
import TraceAnnihilator
import NativeFour
import RectangularRanks
import SecondResponseBudget
/-! Weak generic evaluation-plane cap9, enough for the nozero-square
Hopf bound and hence the universal second-response rank≤5. No sharp
arbitrary four-space bound is used here. -/
open scoped BigOperators
namespace M3Foundation
open M3Native M3Conductor
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem MatrixTape.BrentExact.Uspan_four_weak_nine
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h : T.BrentExact) (hI : Fintype.card I = 21)
    (G : Finset I) (hG : Module.finrank K (activeU T G) ≤ 4) : G.card≤9 := by
  classical
  let E := traceAnnihilator (activeU T G)
  have he := finrank_traceAnnihilator (activeU T G)
  simp only [Fintype.card_fin] at he
  have hdim : 5≤Module.finrank K E := by
    change Module.finrank K (activeU T G) + Module.finrank K E = 3*3 at he
    omega
  have hsup : supported T.rotate Gᶜ E := by
    intro A hA i hi
    have hg : i∈G := by simpa using hi
    have hh := (mem_traceAnnihilator_iff _ _).mp hA (T.U i) (activeU_mem T G i hg)
    change ∑ q, ∑ p, A q p * T.U i p q = 0
    have hh' := (tracePairLin_symm A (T.U i)).trans hh
    exact hh'
  have hb := native_f_ge_four h.rotate (by simp) (by simp) (by simp) Gᶜ E hsup (by omega)
  rw [Finset.card_compl,hI] at hb
  omega

theorem MatrixTape.BrentExact.evalPlane_all_x_weak_nine
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h : T.BrentExact) (hI : Fintype.card I = 21)
    (G : Finset I) (hEval : ∀ t : V3 K, Module.finrank K (evalOn (activeU T G) t).range ≤ 2) :
    G.card≤9 := by
  classical
  by_cases hd : Module.finrank K (activeU T G)≤4
  · exact h.Uspan_four_weak_nine hI G hd
  · obtain ⟨H,hH,hcol⟩ := evalPlane_commonImage (activeU T G) (by omega) hEval
    have hAnn := Subspace.finrank_add_finrank_dualAnnihilator_eq H
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hAnn
    have hpos : 0 < Module.finrank K H.dualAnnihilator := by omega
    have he : H.dualAnnihilator ≠ ⊥ := by
      intro he
      rw [he,finrank_bot] at hpos
      omega
    obtain ⟨f,hf,hf0⟩ := (Submodule.ne_bot_iff _).mp he
    have hd' : Module.finrank K f.ker+1=3 := by
      simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using nonzeroForm_ker_finrank f hf0
    have hkerdim : Module.finrank K f.ker=2 := by omega
    have hplane : planeGroup T f.ker G := by
      intro i hi q
      exact (Submodule.mem_dualAnnihilator f).mp hf _ (hcol (T.U i) (activeU_mem T G i hi) q)
    exact weak_plane9 h (by simp) (by simp) (by simp) (by omega) f.ker hkerdim G hplane

noncomputable def maskZeroSet (T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta u : V3 K) : Finset I := by
  classical
  exact Finset.univ.filter (fun i=>T.maskLin eta u i=0)

theorem MatrixTape.BrentExact.mask_zero_count_weak_nine
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h : T.BrentExact) (hI : Fintype.card I = 21) (eta : V3 K)
    (hgood : ∀ G : Finset I, Module.finrank K (evalOn (activeU T G) eta).range ≤ 2 →
      ∀ x : V3 K, Module.finrank K (evalOn (activeU T G) x).range ≤ 2)
    (u : V3 K) (hu : u≠0) :
    (maskZeroSet T eta u).card≤9 := by
  classical
  let G := maskZeroSet T eta u
  let f := dotLin u
  have hf : f≠0 := by
    intro hz
    apply hu
    exact dotLin_injective (by simpa [f] using hz)
  have hd : Module.finrank K f.ker+1=3 := by
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using nonzeroForm_ker_finrank f hf
  have hle : activeU T G ≤ (f.comp (rightApply eta)).ker := by
    apply Submodule.span_le.mpr
    rintro X ⟨i,rfl⟩
    change dotProduct u ((T.U i.val).mulVec eta)=0
    rw [← T.maskLin_dot]
    simpa [G,maskZeroSet] using i.property
  have hr : (evalOn (activeU T G) eta).range ≤ f.ker := by
    rintro x ⟨X,rfl⟩
    exact hle X.property
  have hrank := Submodule.finrank_mono hr
  exact h.evalPlane_all_x_weak_nine hI G (hgood G (by omega))

theorem MatrixTape.BrentExact.mask_square_finrank_ge_five
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h : T.BrentExact) (hI : Fintype.card I = 21) (eta : V3 K) (heta : eta≠0)
    (hgood : ∀ G : Finset I, Module.finrank K (evalOn (activeU T G) eta).range ≤ 2 →
      ∀ x : V3 K, Module.finrank K (evalOn (activeU T G) x).range ≤ 2) :
    5 ≤ Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta)) := by
  classical
  let M := T.maskSpace eta
  have hm : Module.finrank K M = 3 := by simpa using h.finrank_maskSpace eta heta
  have hM : M≠⊥ := by intro hz; rw [hz,finrank_bot] at hm; omega
  have hzero : ∀ a∈M, ∀ b∈M, a≠0 → b≠0 → a*b≠0 := by
    intro a ha b hb ha0 hb0 hz
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hb
    have hu : u≠0 := by intro hz; apply ha0; rw [hz,map_zero]
    have hv : v≠0 := by intro hz; apply hb0; rw [hz,map_zero]
    let G := maskZeroSet T eta u
    let J := maskZeroSet T eta v
    have hg : G.card≤9 := h.mask_zero_count_weak_nine hI eta hgood u hu
    have hj : J.card≤9 := h.mask_zero_count_weak_nine hI eta hgood v hv
    have hc : G∪J = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      have hh := mul_eq_zero.mp (congrFun hz i)
      simpa [G,J,maskZeroSet] using hh
    have hd := Finset.card_union_le G J
    rw [hc,Finset.card_univ,hI] at hd
    omega
  have hh := productSpan_finrank_hopf M M hM hM hzero
  change 5 ≤ Module.finrank K (productSpan M M)
  omega

theorem MatrixTape.BrentExact.secondResponse_rank_le_five
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h : T.BrentExact) (hI : Fintype.card I = 21) (eta : V3 K) (heta : eta≠0)
    (hgood : ∀ G : Finset I, Module.finrank K (evalOn (activeU T G) eta).range ≤ 2 →
      ∀ x : V3 K, Module.finrank K (evalOn (activeU T G) x).range ≤ 2) :
    Module.finrank K (h.secondResponseSpace eta) ≤ 5 := by
  have hs := h.mask_square_finrank_ge_five hI eta heta hgood
  have hb := h.secondResponse_budget eta
  simp only [Fintype.card_fin,hI] at hb
  omega

#print axioms MatrixTape.BrentExact.evalPlane_all_x_weak_nine
#print axioms MatrixTape.BrentExact.mask_square_finrank_ge_five
#print axioms MatrixTape.BrentExact.secondResponse_rank_le_five
end M3Foundation
