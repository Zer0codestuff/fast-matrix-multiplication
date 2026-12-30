import NormalResponseBudget
import NormalStationaryInvariant
/-! Package the actual residual response formulas into the conductor
dimension inequality, and turn equality of code dimensions into diagonal
invariance. No use of an unrestricted residual Brent identity. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Native M3Conductor
variable {K I:Type*} [Field K] [Fintype I]

theorem MatrixTape.RestrictedExact.normal_finrank_physicalE
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N))
    (hN:7≤Module.finrank K (normalTests N)) (eta:Fin 3→K) :
    Module.finrank K (T.physicalE eta)=Module.finrank K (T.conductorE eta) := by
  have hm := (Submodule.equivMapOfInjective T.gammaLin
    (h.gamma_injective_codim2 (by simp) (by simp) hN) (T.physicalE eta)).finrank_eq
  have he : (T.physicalE eta).map T.gammaLin=T.conductorE eta :=
    Submodule.map_comap_eq_self (T.conductorE_le_testCode eta)
  rwa [he] at hm

theorem MatrixTape.RestrictedExact.normal_physical_bound_singleton
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N)) (hN:7≤Module.finrank K (normalTests N))
    (D:NormalComplement (J:=Unit) N) (eta theta theta':Fin 3→K)
    (heta:eta∉normalRankOneColumns N)
    (hli:LinearIndependent K (![eta,theta]:Fin 2→Fin 3→K))
    (hη:dotProduct (D.s ()) eta=0) (hθ:dotProduct (D.s ()) theta=0)
    (hθ':dotProduct (D.s ()) theta'=1) :
    9+2*Module.finrank K (T.conductorE eta)≤Fintype.card I+
      Module.finrank K (T.physicalE eta⊓rowOnlyBank (P:=Fin 3) (K∙Matrix.vecMul (D.s ()) (D.basis ()).val) :
        Submodule K (Matrix (Fin 3) (Fin 3) K)) := by
  classical
  let R:=T.liftNormal D
  let L : Submodule K (Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 3→K)) :=
    Submodule.span K (Set.range (R.physicalQ eta))
  have hEta : ∀ C,physicalRankMap C eta∈L := by
    intro C
    rw [← h.normal_physicalQ_sum_gamma D eta (by intro j; cases j; exact hη) C]
    exact L.sum_mem (fun i hi=>L.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩))
  have hE : ∀ C∈T.physicalE eta,∀ ξ,D.adjustedRankMapLin ξ C∈L := by
    intro C hC ξ
    let F:=L.comap (D.adjustedRankMapLin ξ)
    have hle:T.conductorE eta≤F.map T.gammaLin := by
      apply Submodule.span_le.mpr
      rintro _ ⟨m,hm,d,hd,rfl⟩
      obtain ⟨u,rfl⟩:=hm
      obtain ⟨C',hrep⟩:=T.exists_conductor_rep eta d hd
      have hmem : D.adjustedRankMapLin ξ (C' u)∈L := by
        have hh:=h.normal_physicalQ_sum_conductor D eta heta d C' hrep ξ u
        have hsum : (∑ j : Unit,D.correction (C' u) ξ j)=D.correction (C' u) ξ ():=by simp
        rw [hsum] at hh
        rw [D.adjustedRankMapLin_apply,← hh]
        exact L.sum_mem (fun i hi=>L.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩))
      refine ⟨C' u,hmem,?_⟩
      funext i
      exact hrep u i
    obtain ⟨C',hmem,he⟩:=hle hC
    have hh := h.gamma_injective_codim2 (by simp) (by simp) hN he
    subst C'
    exact hmem
  have hb:=normal_response_dimension_singleton D (T.physicalE eta) L eta theta theta' hli hη hθ hθ' hEta hE
  have hL:Module.finrank K L≤Fintype.card I:=finrank_range_le_card (R.physicalQ eta)
  rw [h.normal_finrank_physicalE hN eta] at hb
  exact hb.trans (Nat.add_le_add_right hL _)

theorem MatrixTape.conductorD_le_E_of_one
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (h1:1∈T.maskSpace eta) : T.conductorD eta≤T.conductorE eta := by
  intro d hd
  apply Submodule.subset_span
  exact ⟨1,h1,d,hd,by simp⟩

theorem MatrixTape.normal_conductor_invariant_of_equal
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (h1:1∈T.maskSpace eta)
    (he:Module.finrank K (T.conductorD eta)=Module.finrank K (T.conductorE eta)) :
    DiagInvariant (T.maskForm eta) (T.conductorD eta) := by
  have hde : T.conductorD eta=T.conductorE eta :=
    Submodule.eq_of_le_of_finrank_le (T.conductorD_le_E_of_one eta h1) (by rw [he])
  intro u d hd
  rw [hde]
  apply Submodule.subset_span
  exact ⟨T.maskLin eta u,⟨u,rfl⟩,d,hd,rfl⟩

#print axioms MatrixTape.RestrictedExact.normal_physical_bound_singleton
#print axioms MatrixTape.normal_conductor_invariant_of_equal
end M3Foundation
