import EvalPlaneWeakNine
import LiteralFiveCapacity
import LiteralDownwardCapacity
/-! Strong generic eval-plane cap eight from actual literal span-five and
physical plane bounds. No ordinary sharp cap-four theorem needed. -/
namespace M3Foundation
open M3Native M3Conductor
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem MatrixTape.BrentExact.Uspan_four_eight
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h : T.BrentExact) (hI : Fintype.card I = 21)
    (G : Finset I) (hG : Module.finrank K (activeU T G) ≤ 4) : G.card≤8 := by
  have hcap (J:Finset I) (hJ:Module.finrank K (labelSpan (K:=K) T.U J)≤5) : J.card≤9 :=
    literalFiveCapacity_W h.rotate (by simp) (by simp) (by simp) (by omega) J hJ
  have hb := literal_span_cap_downward (K:=K) T.U 5 9 4 (by decide) (by omega) hcap G hG
  omega

theorem MatrixTape.BrentExact.evalPlane_all_x_eight
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h : T.BrentExact) (hI : Fintype.card I = 21)
    (G : Finset I) (hEval : ∀ t : V3 K, Module.finrank K (evalOn (activeU T G) t).range ≤ 2) :
    G.card≤8 := by
  classical
  by_cases hd : Module.finrank K (activeU T G)≤4
  · exact h.Uspan_four_eight hI G hd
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
    exact M3SharpPlane.sharp_plane8 h (by simp) (by simp) (by simp) (by omega) f.ker hkerdim G hplane

#print axioms MatrixTape.BrentExact.evalPlane_all_x_eight
end M3Foundation
