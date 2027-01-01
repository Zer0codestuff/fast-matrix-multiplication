import SymbolicZeroStationMovingData
import SymbolicFixedConicLiteral
import CapacityIntegration
import RestrictedGroupCost

/-! Each low group is contained in one fixed physical column bank,
so has at most three literal labels. Each high group compresses to
one native pair. Both statements concern the actual rational chart. -/
noncomputable section
namespace M3Integration
open Classical
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem activeGroup_mem {F J:Type*} [Field F] [Fintype J] [DecidableEq J] (g:I→J) (w:I→F) (j:J) (i:I):
    i∈activeGroup g w j↔g i=j∧w i≠0:=by
  simp [activeGroup]

theorem affine_gauge_ray_ne_zero (A:(Fin 3→SourceField K)≃ₗ[SourceField K](Fin 3→SourceField K))
    (t:SourceField K):A (affineQuad t)≠0 := by
  intro hz
  have hh:=A.injective (hz.trans (map_zero A).symm)
  have he:=congrFun hh 0
  simp [affineQuad] at he

theorem symbolic_group_low_bank
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (S:RationalZeroStationData T)
    (sigma:I→SourceField K) (hsigma:∀i,S.w i≠0→sigma i≠0)
    (hA:∀i,S.w i≠0→((symbolicTape T).U i).mulVec (symbolicSource K)=
      sigma i • S.A (affineQuad (S.t (S.g i))))
    (j:Fin S.n) (i0:I) (hi0:i0∈activeGroup S.g S.w j) (hlow:literalLowU T i0):
    ∃ p:Fin 3→K,p≠0∧∀i∈activeGroup S.g S.w j,T.U i∈pointBank p := by
  obtain ⟨p,hp,hP⟩:=hlow
  have hg0:S.g i0=j:=((activeGroup_mem S.g S.w j i0).mp hi0).1
  have hw0:S.w i0≠0:=((activeGroup_mem S.g S.w j i0).mp hi0).2
  have hNZ0:((symbolicTape T).U i0).mulVec (symbolicSource K)≠0:=by
    rw [hA i0 hw0]
    exact smul_ne_zero (hsigma _ hw0) (affine_gauge_ray_ne_zero S.A _)
  obtain ⟨r0,hr0,hR0⟩:=literal_low_ray_at_symbolic T i0 p hp hP hNZ0
  refine ⟨p,hp,?_⟩
  intro i hi
  have hgi:S.g i=j:=((activeGroup_mem S.g S.w j i).mp hi).1
  have hwi:S.w i≠0:=((activeGroup_mem S.g S.w j i).mp hi).2
  have hNZ:((symbolicTape T).U i).mulVec (symbolicSource K)≠0:=by
    rw [hA i hwi]
    exact smul_ne_zero (hsigma _ hwi) (affine_gauge_ray_ne_zero S.A _)
  have hlowi:literalLowU T i:=by
    by_contra hn
    obtain ⟨c,hc⟩:=symbolic_group_high_proportional T i i0 hn (fun a b=>by
      rw [hA i hwi,hA i0 hw0,hgi,hg0]
      simp only [Pi.smul_apply,smul_eq_mul]
      ring)
    have hc0:c≠0:=by
      intro hz
      have hh:T.U i0=0:=by rw [hc,hz,zero_smul]
      apply hNZ0
      change ((T.U i0).map (sourceEmbedding K)).mulVec (symbolicSource K)=0
      rw [hh]
      simp
    have hu:T.U i=c⁻¹ • T.U i0:=by rw [hc,smul_smul,inv_mul_cancel₀ hc0,one_smul]
    apply hn
    refine ⟨p,hp,?_⟩
    rw [hu]
    exact Submodule.smul_mem _ _ hP
  obtain ⟨q,hq,hQ⟩:=hlowi
  obtain ⟨r,hr,hR⟩:=literal_low_ray_at_symbolic T i q hq hQ hNZ
  have hRay:sourceConstVec q∈(SourceField K)∙sourceConstVec p:=by
    have hh:r • sourceConstVec q=sigma i • S.A (affineQuad (S.t j)):=by
      rw [←hR,hA i hwi,hgi]
    have h0:r0 • sourceConstVec p=sigma i0 • S.A (affineQuad (S.t j)):=by
      rw [←hR0,hA i0 hw0,hg0]
    have hq':=eq_div_smul_of_smul_eq r (sigma i) hr _ _ hh
    have hp':=eq_div_smul_of_smul_eq (sigma i0) r0 (hsigma i0 hw0) _ _ h0.symm
    rw [hq',hp',smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hqP:=sourceConstVec_line_reflect p q hp hRay
  intro k
  exact ((Submodule.span_singleton_le_iff_mem _ _).mpr hqP) (hQ k)

theorem symbolic_low_group_card
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (P:FixedGenericProfile T) (hd:P.d=3) (D:RationalMovingZeroStation T P hd)
    (h:T.BrentExact) (hi:Fintype.card I≤21) (j:Fin D.S.n) (hj:j∈D.low):
    (activeGroup D.S.g D.S.w j).card≤3 := by
  obtain ⟨i0,hg,hw,hlow⟩:=(D.lowSpec j).mp hj
  have hi0:i0∈activeGroup D.S.g D.S.w j:=by simp [activeGroup,hg,hw]
  obtain ⟨p,hp,hP⟩:=symbolic_group_low_bank D.S D.sigma D.hsigma D.hEval j i0 hi0 hlow
  exact M3PlaneFilter.exact_point_capacity3 h hi p hp _ hP

theorem heldLiteralSpan_le_card {F:Type*} [Field F] (U:I→MatThree F) (G:Finset I):
    Module.finrank F (heldLiteralSpan U G)≤G.card := by
  unfold heldLiteralSpan
  simpa only [Fintype.card_coe,Set.finrank] using (finrank_range_le_card (R:=F) (fun i:G=>U i.val))

theorem heldLiteralSpan_le_one {F:Type*} [Field F] (U:I→MatThree F) (G:Finset I)
    (X:MatThree F) (h:∀i∈G,U i∈F∙X):
    Module.finrank F (heldLiteralSpan U G)≤1 := by
  have hle:heldLiteralSpan U G≤F∙X:=Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact h i i.property)
  apply (Submodule.finrank_mono hle).trans
  by_cases hx:X=0
  · rw [hx,Submodule.span_zero_singleton,finrank_bot]
    decide
  · rw [finrank_span_singleton hx]

theorem symbolic_group_cost_le_three
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (P:FixedGenericProfile T) (hd:P.d=3) (D:RationalMovingZeroStation T P hd)
    (h:T.BrentExact) (hi:Fintype.card I≤21) (j:Fin D.S.n):
    heldPairCost (symbolicTape T).U (symbolicTape T).V (activeGroup D.S.g D.S.w j)≤3 := by
  let G:=activeGroup D.S.g D.S.w j
  by_cases hj:j∈D.low
  · have hh:=symbolic_low_group_card P hd D h hi j hj
    exact (min_le_left _ _).trans ((heldLiteralSpan_le_card _ G).trans hh)
  · obtain ⟨U,hU⟩:=D.highSpec j hj
    have h1:Module.finrank (SourceField K) (heldLiteralSpan (symbolicTape T).U G)≤1:=by
      apply heldLiteralSpan_le_one _ G U
      intro i hi
      have hg:D.S.g i=j:= ((activeGroup_mem D.S.g D.S.w j i).mp hi).1
      have hw:D.S.w i≠0:=((activeGroup_mem D.S.g D.S.w j i).mp hi).2
      exact Submodule.mem_span_singleton.mpr ⟨D.sigma i,(hU i hg hw).symm⟩
    exact (min_le_left _ _).trans (h1.trans (by decide))

set_option pp.fullNames true
#print axioms activeGroup_mem
#print axioms symbolic_group_low_bank
#print axioms symbolic_low_group_card
#print axioms heldLiteralSpan_le_card
#print axioms heldLiteralSpan_le_one
#print axioms symbolic_group_cost_le_three
end M3Integration
