import PencilSymmetryGauge
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
/-! A five-dimensional simultaneous-symmetry bank for a joint-kernel-
free binary pencil forces proportional, invertible pencil matrices.
The proof uses literal rank and matrix gauges only. -/
open scoped Matrix
namespace M3Foundation
open Module Matrix
variable {K:Type*} [Field K]

theorem joint_pencil_has_rank_ge_two (A B:PenaltyMat K)
    (hjoint:∀ u:Fin 3→K,A.mulVec u=0→B.mulVec u=0→u=0):2≤A.rank∨2≤B.rank:=by
  let f:=A.mulVecLin.prod B.mulVecLin
  have hi:Function.Injective f:=by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro u hu
    have hh:f u=0:=hu
    exact hjoint u (congrArg Prod.fst hh) (congrArg Prod.snd hh)
  have hle:f.range≤A.mulVecLin.range.prod B.mulVecLin.range:=by
    rintro w ⟨x,rfl⟩
    exact ⟨⟨x,rfl⟩,⟨x,rfl⟩⟩
  have hh:=Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hi,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
    (Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod,Matrix.finrank_range_mulVecLin,Matrix.finrank_range_mulVecLin] at hh
  omega

theorem rankThree_det_unit (A:PenaltyMat K) (hr:A.rank=3):IsUnit A.det:=by
  apply (Matrix.isUnit_iff_isUnit_det A).mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  apply Matrix.mulVec_surjective_iff_rank_eq_card.mpr
  rwa [Fintype.card_fin]

theorem large_symmetry_pencil_scalar (A B:PenaltyMat K)
    (hjoint:∀ u:Fin 3→K,A.mulVec u=0→B.mulVec u=0→u=0)
    (E:Submodule K (PenaltyMat K)) (hA:E≤symmetryBank A) (hB:E≤symmetryBank B)
    (he:5≤Module.finrank K E): (∃ a:K,B=a•A)∨(∃ a:K,A=a•B):=by
  have ha:=Matrix.rank_le_card_width A
  have hb:=Matrix.rank_le_card_width B
  rw [Fintype.card_fin] at ha hb
  rcases joint_pencil_has_rank_ge_two A B hjoint with h2|h2
  · by_cases hr:A.rank=2
    · have hpen:=rankTwo_gauge_joint_penalty A B hr hjoint E hA hB
      omega
    · exact Or.inl (regular_gauge_scalar_of_five A B (rankThree_det_unit A (by omega)) E hA hB he)
  · have hjoint':∀ u:Fin 3→K,B.mulVec u=0→A.mulVec u=0→u=0:=fun u hb ha=>hjoint u ha hb
    by_cases hr:B.rank=2
    · have hpen:=rankTwo_gauge_joint_penalty B A hr hjoint' E hB hA
      omega
    · exact Or.inr (regular_gauge_scalar_of_five B A (rankThree_det_unit B (by omega)) E hB hA he)

theorem matrix_rank_le_one_of_three_probes (M:PenaltyMat K)
    (eta a b w:Fin 3→K) (hspan:∀ x:Fin 3→K,∃ p q r:K,x=p•eta+q•a+r•b)
    (h0:M.mulVec eta=0) (ha:M.mulVec a∈K∙w) (hb:M.mulVec b∈K∙w):M.rank≤1:=by
  classical
  have hle:M.mulVecLin.range≤K∙w:=by
    rintro y ⟨x,rfl⟩
    obtain ⟨p,q,r,rfl⟩:=hspan x
    change M.mulVec (p•eta+q•a+r•b)∈K∙w
    rw [Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_smul,h0,smul_zero,zero_add]
    exact Submodule.add_mem _ (Submodule.smul_mem _ q ha) (Submodule.smul_mem _ r hb)
  rw [←Matrix.finrank_range_mulVecLin]
  exact (Submodule.finrank_mono hle).trans (finrank_span_le_card (R:=K) ({w}:Set (Fin 3→K)))

#print axioms joint_pencil_has_rank_ge_two
#print axioms large_symmetry_pencil_scalar
#print axioms matrix_rank_le_one_of_three_probes
end M3Foundation
