import MovingResponseFrame
import SymbolicPairProjection
import RestrictedGroupCost

/-! When evaluation of the physical normal bank at a conic node
is surjective, a projected V matrix is recoverable from that
group's normalized response column. This exact linear injection
avoids any inference from merely pointwise proportionality. -/
noncomputable section
namespace M3Integration
open Classical
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor Module
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

def normalEvalAt (N:Submodule F (MatThree F)) (a:Fin 3→F) : N→ₗ[F](Fin 3→F) where
  toFun X:=X.val.mulVec a
  map_add' X Y:=by change (X.val+Y.val).mulVec a=_; rw [Matrix.add_mulVec] <;>rfl
  map_smul' c X:=by change (c • X.val).mulVec a=_;rw [Matrix.smul_mulVec] <;> rfl

def projectedVBank (probe:Fin 2→Fin 3→F) : MatThree F→ₗ[F]Matrix (Fin 2) (Fin 3) F where
  toFun V:=Matrix.of probe*V
  map_add' X Y:=Matrix.mul_add _ _ _
  map_smul' c X:=Matrix.mul_smul _ _ _

def groupProjectedResponse {d:Nat}
    (N:Submodule F (MatThree F)) (B:Basis (Fin d) F N) (a:Fin 3→F):
    Matrix (Fin 2) (Fin 3) F→ₗ[F](Fin d×Fin 2→F) where
  toFun V j:=V.mulVec ((B j.1).val.mulVec a) j.2
  map_add' X Y:=by funext j;change ((X+Y).mulVec _ _) =_;rw [Matrix.add_mulVec] <;>rfl
  map_smul' c X:=by funext j;change ((c • X).mulVec _ _)=_;rw [Matrix.smul_mulVec] <;> rfl

theorem groupProjectedResponse_injective {d:Nat}
    (N:Submodule F (MatThree F)) (B:Basis (Fin d) F N) (a:Fin 3→F)
    (hEval:Function.Surjective (normalEvalAt N a)):
    Function.Injective (groupProjectedResponse N B a) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro V hV
  have hz:=LinearMap.mem_ker.mp hV
  apply Matrix.mulVecLin_injective
  apply LinearMap.ext
  intro x
  obtain ⟨X,rfl⟩:=hEval x
  have hsum:∑ k:Fin d,B.repr X k • (B k).val=X.val:=by
    have hh:=congrArg (fun z:N=>z.val) (B.sum_repr X)
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using hh
  funext j
  simp only [Matrix.mulVecLin_apply,Matrix.zero_mulVec,Pi.zero_apply]
  change V.mulVec (X.val.mulVec a) j=0
  rw [←hsum,Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec,Matrix.mulVec_sum,Matrix.mulVec_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro k hk
  have hh:=congrFun hz (k,j)
  change V.mulVec ((B k).val.mulVec a) j=0 at hh
  rw [hh,mul_zero]

theorem responseColumn_group_formula {d:Nat}
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→F)
    (N:Submodule F (MatThree F)) (B:Basis (Fin d) F N) (probe:Fin 2→Fin 3→F)
    (i:I) (sigma:F) (a:Fin 3→F) (hA:(T.U i).mulVec eta=sigma • a):
    responseColumn T eta N B probe i=
      sigma • groupProjectedResponse N B a (projectedVBank probe (T.V i)) := by
  funext j
  rcases j with ⟨k,s⟩
  change dotProduct (probe s) ((T.V i*(B k).val*T.U i).mulVec eta)=
    sigma*((Matrix.of probe*T.V i).mulVec ((B k).val.mulVec a)) s
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hA,Matrix.mulVec_smul,
    Matrix.mulVec_smul,dotProduct_smul,←Matrix.mulVec_mulVec]
  rfl

theorem group_projected_response_rank {d:Nat}
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→F)
    (N:Submodule F (MatThree F)) (B:Basis (Fin d) F N) (probe:Fin 2→Fin 3→F)
    (G:Finset I) (sigma:I→F) (a:Fin 3→F)
    (hS:∀i∈G,sigma i≠0) (hA:∀i∈G,(T.U i).mulVec eta=sigma i • a)
    (hEval:Function.Surjective (normalEvalAt N a)):
    Module.finrank F ((heldLiteralSpan T.V G).map (projectedVBank probe))=
      Module.finrank F (Submodule.span F (Set.range fun i:G=>responseColumn T eta N B probe i.val)) := by
  let L:=(heldLiteralSpan T.V G).map (projectedVBank probe)
  let R:=Submodule.span F (Set.range fun i:G=>responseColumn T eta N B probe i.val)
  let f:=groupProjectedResponse N B a
  have hImage:L.map f=R:=by
    unfold L R heldLiteralSpan
    rw [Submodule.map_span,Submodule.map_span,←Set.range_comp,←Set.range_comp]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change f (projectedVBank probe (T.V i.val))∈_
      have he:=responseColumn_group_formula T eta N B probe i.val (sigma i.val) a (hA i i.property)
      have hh:f (projectedVBank probe (T.V i.val))=(sigma i.val)⁻¹ • responseColumn T eta N B probe i.val:=by
        rw [he,smul_smul,inv_mul_cancel₀ (hS i i.property),one_smul]
      rw [hh]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change responseColumn T eta N B probe i.val∈_
      rw [responseColumn_group_formula T eta N B probe i.val (sigma i.val) a (hA i i.property)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  change Module.finrank F L=Module.finrank F R
  rw [←hImage]
  exact (Submodule.equivMapOfInjective f (groupProjectedResponse_injective N B a hEval) L).finrank_eq

set_option pp.fullNames true
#print axioms groupProjectedResponse_injective
#print axioms responseColumn_group_formula
#print axioms group_projected_response_rank
end M3Integration
