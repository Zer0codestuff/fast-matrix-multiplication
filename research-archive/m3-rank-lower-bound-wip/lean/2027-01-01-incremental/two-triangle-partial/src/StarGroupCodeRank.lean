import TwoTriangleGroupPlanes
import ProductCodeColumnRank

/-! A fixed nonzero literal star direction on a set of labels
cuts the restricted full critical relation code to dimension≤2.
The normalized dual tester space on that set lies in its exact
physical column plane. No assumption of full overall activity. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
local notation "TFwd" => M3Foundation.TwoTriangle.forward
local notation "TPlus" => M3Foundation.TwoTriangle.plusStar

theorem fixed_second_product_restrict_rank (u v:Fin 2→Fin 10→K) (J:Finset (Fin 10)) (θ:Fin 2→K)
    (h:∀i∈J,(fun j=>v j i)∈K∙θ):Module.finrank K ((productCode u v).map (restrictWord J))≤2:=by
  classical
  have hex (i:↥J):∃c:K,c • θ=(fun j=>v j i.val):=Submodule.mem_span_singleton.mp (h i.val i.property)
  choose c hc using hex
  let w:Fin 2→(↥J→K):=fun p i=>u p i.val*c i
  have hle:(productCode u v).map (restrictWord J)≤Submodule.span K (Set.range w):=by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro a ⟨pq,rfl⟩
    change restrictWord J (productWord u v pq)∈Submodule.span K (Set.range w)
    have he:restrictWord J (productWord u v pq)=θ pq.2 • w pq.1:=by
      funext i
      have hh:=congrFun (hc i) pq.2
      change c i*θ pq.2=v pq.2 i.val at hh
      change u pq.1 i.val*v pq.2 i.val=θ pq.2*(u pq.1 i.val*c i)
      rw [←hh];ring
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨pq.1,rfl⟩)
  have hd:=Submodule.finrank_mono hle
  have hr:=finrank_range_le_card (R:=K) w
  rw [Fintype.card_fin] at hr
  exact hd.trans hr

theorem groupColPlane_rank (θ:Fin 2→K) (hθ:θ≠0):Module.finrank K (groupColPlane θ)=2:=by
  classical
  let a:Vec3 K:=![0,1,0]
  let t:Vec3 K:=![θ 0,0,θ 1]
  have ht:t≠0:=by
    intro he
    apply hθ
    funext j;fin_cases j
    · exact congrFun he (0:Fin 3)
    · exact congrFun he (2:Fin 3)
  have hli:LinearIndependent K (![a,t]:Fin 2→Vec3 K):=by
    apply linearIndependent_fin2.mpr
    refine ⟨ht,?_⟩
    intro c he
    have hh:=congrFun he (1:Fin 3)
    simp [a,t,Pi.smul_apply] at hh
  have he:groupColPlane θ=Submodule.span K (Set.range (![a,t]:Fin 2→Vec3 K)):=by
    unfold groupColPlane
    congr 1
    ext x;constructor
    · intro hx
      have hx':x=a∨x=t:=by simpa [a,t] using hx
      rcases hx' with rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;>simp [a,t]
  rw [he,finrank_span_eq_card hli,Fintype.card_fin]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

theorem codeVf_eq_relation_of_rank_three (h3:Module.finrank K D.codeVf=3):D.codeVf=relationSpace D.R.V:=by
  apply Submodule.eq_of_le_of_finrank_le D.codeVf_le
  rw [D.relation_V_rank,h3]

noncomputable def starGroupSection (J:Finset (Fin 10)):Submodule K (Mat3 K):=
  (D.normalV.testSection (coordinateSupport J)).map D.normalV.normalSpace.subtype

theorem starGroupSection_dim (h3:Module.finrank K D.codeVf=3) (J:Finset (Fin 10)) (θ:Fin 2→K)
    (h:∀i∈J,maskEval TPlus (D.R.W i)∈K∙θ):J.card≤Module.finrank K (D.starGroupSection J)+2:=by
  have hr:=normalized_section_dim D.normalV (relationSpace D.R.V) (betaLin_range_annihilator D.R) J
  have he:Module.finrank K (D.starGroupSection J)=Module.finrank K (D.normalV.testSection (coordinateSupport J)):=
    (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq.symm
  have hcap:=fixed_second_product_restrict_rank (wordsOf (TFwd (D.C.x 5)) D.R.U) (wordsOf TPlus D.R.W) J θ h
  change Module.finrank K (D.codeVf.map (restrictWord J))≤2 at hcap
  rw [D.codeVf_eq_relation_of_rank_three h3] at hcap
  omega

theorem starGroupSection_in_plane (J:Finset (Fin 10)) (θ:Fin 2→K)
    (h:∀i∈J,maskEval TPlus (D.R.W i)∈K∙θ):
    D.starGroupSection J≤columnBank (Q:=Fin 3) (groupColPlane θ):=by
  rintro B ⟨x,hx,rfl⟩
  change x.val∈columnBank (Q:=Fin 3) (groupColPlane θ)
  rw [D.normalized_V_outer_sum x J hx]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  intro j
  change (fun p=>dyad ((D.R.W i).col 2) ((D.R.U i).row 2) p j)∈groupColPlane θ
  have he:(fun p=>dyad ((D.R.W i).col 2) ((D.R.U i).row 2) p j)=((D.R.U i).row 2 j) • (D.R.W i).col 2:=by
    funext p;simp [dyad,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he]
  exact Submodule.smul_mem _ _ (plus_mask_col _ _ (h i hi))

theorem starGroupSection_coeff_zero (J:Finset (Fin 10)) (M:Mat3 K) (hm:M∈D.starGroupSection J):
    (∀i∉J,D.R.beta M i=0)∧D.normalV.s₀ M=0∧D.normalV.s₁ M=0:=by
  obtain ⟨x,hx,rfl⟩:=hm
  exact ⟨(coordinateSupport_iff J _).mp hx,LinearMap.mem_ker.mp x.property.1,LinearMap.mem_ker.mp x.property.2⟩

end ExactTriangleChart
#print axioms fixed_second_product_restrict_rank
#print axioms groupColPlane_rank
#print axioms ExactTriangleChart.starGroupSection_dim
#print axioms ExactTriangleChart.starGroupSection_in_plane
end M3TwoTriangle
