import GaleProjectionRank

/-! Exact local full-active Gale group data in target V. The premises
are precisely what the projective code geometry must prove; none
assert a rank bound or hidden supported-test property. -/
noncomputable section
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
local notation "TFwd" => M3Foundation.TwoTriangle.forward
local notation "TRev" => M3Foundation.TwoTriangle.reverse
local notation "TPlus" => M3Foundation.TwoTriangle.plusStar
local notation "TMinus" => M3Foundation.TwoTriangle.minusStar

structure VFullactiveGroup (D:ExactTriangleChart K) (J:Finset (Fin 10)) where
  lam:{i // i∈J}→K
  lamNZ:∀i,lam i≠0
  gale:(relationSpace D.R.V).map (restrictWord J)=K∙lam
  θ:Fin 2→K
  η:Fin 2→K
  θNZ:θ≠0
  ηNZ:η≠0
  p:Fin 2→K
  q:Fin 2→K
  starW:∀i∈J,maskEval TPlus (D.R.W i)∈K∙θ
  starU:∀i∈J,maskEval TMinus (D.R.U i)∈K∙η
  topU:∀i∈J,maskEval (TFwd (D.C.x 5)) (D.R.U i)∈K∙p
  topW:∀i∈J,maskEval (TRev (D.C.x 1)) (D.R.W i)∈K∙q
  topUNZ:∀i∈J,maskEval (TFwd (D.C.x 5)) (D.R.U i)≠0
  topWNZ:∀i∈J,maskEval (TRev (D.C.x 1)) (D.R.W i)≠0

namespace VFullactiveGroup
variable {D:ExactTriangleChart K} {J:Finset (Fin 10)} (G:VFullactiveGroup D J)

abbrev E (_G:VFullactiveGroup D J) := (D.normalV.testSection (coordinateSupport J))

def physical : G.E→ₗ[K]Mat3 K:=
  D.normalV.normalSpace.subtype.comp G.E.subtype
def coeff : G.E→ₗ[K]({i // i∈J}→K):=
  (restrictWord J).comp (D.normalV.normalMap.comp G.E.subtype)

theorem physical_inj:Function.Injective G.physical:=
  D.normalV.normalSpace.subtype_injective.comp G.E.subtype_injective

theorem physical_plane (x:G.E):G.physical x∈groupDoublePlane G.θ G.η:=
  D.normalized_V_group_plane x.val J x.property G.θ G.η G.starW G.starU

theorem E_dim (hJ:J.Nonempty):Module.finrank K G.E+1=J.card:=by
  have he:=normalized_section_dim D.normalV (relationSpace D.R.V)
    (betaLin_range_annihilator D.R) J
  rw [G.gale,finrank_span_singleton] at he
  · exact he
  · intro hn
    obtain ⟨i,hi⟩:=hJ
    exact G.lamNZ ⟨i,hi⟩ (congrFun hn ⟨i,hi⟩)

theorem E_dim_le_four:Module.finrank K G.E≤4:=by
  have hle:G.physical.range≤groupDoublePlane G.θ G.η:=by
    rintro B ⟨x,rfl⟩;exact G.physical_plane x
  have hr:=Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj G.physical_inj] at hr
  exact hr.trans (groupDoublePlane_dim_le G.θ G.η G.θNZ)

theorem pair_coeff (i j:{i // i∈J}):∃x:G.E,G.coeff x=Pi.single i (G.lam i)⁻¹-Pi.single j (G.lam j)⁻¹:=by
  obtain ⟨B,hB⟩:=normalized_pair_selector D.normalV (relationSpace D.R.V)
    (betaLin_range_annihilator D.R) J G.lam G.gale i j (G.lamNZ i) (G.lamNZ j)
  have he:B∈G.E:=by
    change D.normalV.normalMap B∈coordinateSupport J
    rw [hB]
    exact ⟨inversePairWord G.lam i j,rfl⟩
  refine ⟨⟨B,he⟩,?_⟩
  change restrictWord J (D.normalV.normalMap B)=_
  rw [hB,extendWord_restrict] <;>rfl

theorem coeff_hyperplane (x:G.E):∑ i:{i // i∈J},G.coeff x i*G.lam i=0:=
  supported_coeff_hyperplane D.normalV (relationSpace D.R.V)
    (betaLin_range_annihilator D.R) J G.lam G.gale x.val x.property

theorem coeff_outside_zero (x:G.E) (i:Fin 10) (hi:i∉J):
    D.residualCoeffV x.val i=0:=
  (coordinateSupport_iff J _).mp x.property i hi

theorem coeff_value (x:G.E) (i:{i // i∈J}):G.coeff x i=D.residualCoeffV x.val i:=rfl

include G in
theorem card_le_five (hJ:J.Nonempty):J.card≤5:=by
  have h:=G.E_dim hJ
  have hh:=G.E_dim_le_four
  omega

end VFullactiveGroup

theorem line_first_nonzero (w:Fin 2→K) (v:Fin 2→K)
    (hw:w 0≠0) (hv:v≠0) (h:v∈K∙w):v 0≠0:=by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
  have hc0:c≠0:=by
    intro hz;apply hv;rw [←hc,hz,zero_smul]
  rw [←hc,Pi.smul_apply,smul_eq_mul]
  exact mul_ne_zero hc0 hw

theorem line_first_nonzero_base (w v:Fin 2→K) (hv:v 0≠0) (h:v∈K∙w):w 0≠0:=by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
  intro hw;apply hv;rw [←hc,Pi.smul_apply,smul_eq_mul,hw,mul_zero]

#print axioms VFullactiveGroup.E_dim
#print axioms VFullactiveGroup.pair_coeff
#print axioms VFullactiveGroup.card_le_five
end M3TwoTriangle
