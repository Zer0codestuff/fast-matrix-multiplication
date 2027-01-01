import TriangleSupportSets
import CommonStarHeldRank
import NativeFiveStrict

/-! Four zero top masks would leave six active labels with two
literal relations. Their annihilator has dimension at least five;
known V2 is also annihilated, so only fourteen labels remain.
Strict native f5 forces every remaining coefficient to be nonzero
somewhere, in particular both owned A-solo evaluations beta5/6. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem native_five14_ge {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G:Finset I) (E:Submodule K (Mat3 K)) (hE:supported T G E) (hd:5≤Module.finrank K E):14≤G.card:=by
  obtain ⟨v,hv⟩:=exists_linearIndependent_of_le_finrank (R:=K) (M:=E) (n:=5) hd
  let E0:=(Submodule.span K (Set.range v)).map E.subtype
  have hE0:Module.finrank K E0=5:=by
    rw [←(Submodule.equivMapOfInjective E.subtype Subtype.val_injective _).finrank_eq,finrank_span_eq_card hv,Fintype.card_fin]
  have hsub:E0≤E:=by rintro B ⟨x,hx,rfl⟩;exact x.property
  exact native_five14 h (by decide) G E0 (fun B hB i hi=>hE B (hsub hB) i hi) hE0

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

noncomputable abbrev StarAnn := normalTests D.VactiveSpan

noncomputable def starSupport:Finset TriangleSlots:=oldKnownSet (Finset.univ.erase 2) D.fwdZeroU

theorem fwdActive_card:D.fwdActiveU.card+D.fwdZeroU.card=10:=by
  unfold fwdActiveU
  simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D.fwdZeroU)

theorem starSupport_card (hz:D.fwdZeroU.card=4):D.starSupport.card=14:=by
  classical
  rw [starSupport,oldKnownSet,Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,hz]
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hi
    obtain ⟨q,hq,hEq⟩:=Finset.mem_image.mp hj
    contradiction

theorem starAnn_dim_ge5 (h2:Module.finrank K D.codeVf=2) (hz:D.fwdZeroU.card=4):5≤Module.finrank K D.StarAnn:=by
  have hc:=D.fwdActive_card
  have hr:=D.VactiveSpan_rank h2
  have he:=normalTests_finrank D.VactiveSpan
  rw [Fintype.card_fin] at he
  change Module.finrank K D.StarAnn+Module.finrank K D.VactiveSpan=9 at he
  omega

theorem starAnn_supported:supported (D.C.extend D.R).rotate.rotate D.starSupport D.StarAnn:=by
  intro B hB i hi
  rcases i with i|i
  · have he:i=2:=by
      by_contra hn
      exact hi ((oldKnownSet_inl_iff _ _ _).mpr (Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩))
    subst i
    change (D.C.extend D.R).beta B (Sum.inl 2)=0
    rw [←raw_beta_eq (D.C.extend D.R) B (Sum.inl 2)]
    change M3Foundation.TwoTriangle.beta B (D.C.V 2)=0
    rw [D.beta_B10_eq B]
    exact D.Vactive_ann_B10_zero B hB
  · change D.R.beta B i=0
    have he:i∈D.fwdActiveU:=by
      simp [fwdActiveU]
      intro hi'
      exact hi ((oldKnownSet_inr_iff _ _ _).mpr hi')
    exact D.Vactive_ann_beta_zero B hB i he

theorem starSupport_all_active (h2:Module.finrank K D.codeVf=2) (hz:D.fwdZeroU.card=4)
    (i:TriangleSlots) (hi:i∈D.starSupport):∃B∈D.StarAnn,(D.C.extend D.R).beta B i≠0:=by
  classical
  by_contra hn
  push_neg at hn
  have hs:supported (D.C.extend D.R).rotate.rotate (D.starSupport.erase i) D.StarAnn:=by
    intro B hB j hj
    by_cases he:j=i
    · subst j;exact hn B hB
    · exact D.starAnn_supported B hB j (fun h=>hj (Finset.mem_erase.mpr ⟨he,h⟩))
  have hmin:=native_five14_ge D.exact.rotate.rotate _ _ hs (D.starAnn_dim_ge5 h2 hz)
  rw [Finset.card_erase_of_mem hi,D.starSupport_card hz] at hmin
  omega

end ExactTriangleChart
#print axioms native_five14_ge
#print axioms ExactTriangleChart.starAnn_dim_ge5
#print axioms ExactTriangleChart.starSupport_all_active
end M3TwoTriangle
