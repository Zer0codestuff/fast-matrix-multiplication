import FrobNormalDual
import RestrictedSplitLow
import HankelResponseRelation

/-! Any fixed E5 supported on at most17 literal low-U terms has
exact complementary normal bank. For n17 the four inactive W_i
are a basis; for n16 there is exactly one relation. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem low_support_inactive_normal_span
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (E:Submodule K (MatThree K)) (he:Module.finrank K E=5)
    (G:Finset I) (hG:G.card≤17) (hE:supported T G E)
    (a b:I→Fin 3→K) (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i)) :
    Submodule.span K (Set.range fun j:{i // i∈(Finset.univ\G : Finset I)}=>T.W j.val)=transposeE (frobNormalBank E) := by
  let J:={i // i∈(Finset.univ\G : Finset I)}
  let W:J→MatThree K:=fun j=>T.W j.val
  let S:=Submodule.span K (Set.range fun j=>(W j).transpose)
  let E':=frobNormalBank S
  have hEE':E≤E' := by
    intro C hC
    apply (mem_frobNormalBank_iff S C).mpr
    have hl:S≤(frobToDual C).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [frobToDual_apply]
      exact hE C hC j.val (Finset.mem_sdiff.mp j.property).2
    intro N hN
    exact LinearMap.mem_ker.mp (hl hN)
  have hE'sup:supported T G E' := by
    intro C hC i hiG
    let j:J:=⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hiG⟩⟩
    have hmem:(W j).transpose∈S:=Submodule.subset_span ⟨j,rfl⟩
    have hh:frobToDual C (W j).transpose=0:=(mem_frobNormalBank_iff S C).mp hC _ hmem
    rw [frobToDual_apply] at hh
    exact hh
  have hdim:=restricted_split_low_card_bound T hT E' G hE'sup a b hU
  rw [Fintype.card_fin] at hdim
  have heq:E=E':=Submodule.eq_of_le_of_finrank_le hEE' (by rw [he];change 3*Module.finrank K E'≤G.card at hdim;omega)
  have hS:S=frobNormalBank E := by rw [heq];exact (frobNormalBank_double S).symm
  let tr:=Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K
  have hmap:S.map tr.toLinearMap=Submodule.span K (Set.range W) := by
    change (Submodule.span K (Set.range fun j=>(W j).transpose)).map tr.toLinearMap=_
    rw [Submodule.map_span,←Set.range_comp]
    congr 1
  change Submodule.span K (Set.range W)=(frobNormalBank E).map tr.toLinearMap
  rw [←hS,hmap]

theorem bankMap_subtype_surjective
    {J:Type*} [Fintype J] (L:Submodule K (MatThree K))
    (W:J→MatThree K) (hW:∀ j,W j∈L) (hspan:Submodule.span K (Set.range W)=L) :
    Function.Surjective (bankMap (K:=K) (fun j=> (⟨W j,hW j⟩:L))) := by
  intro X
  have hX:X.val∈(bankMap (K:=K) W).range := by rw [bankMap_range,hspan];exact X.property
  obtain ⟨d,hd⟩:=hX
  refine ⟨d,Subtype.ext ?_⟩
  change ((∑ j:J,d j • (⟨W j,hW j⟩:L):L):MatThree K)=X.val
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul]
  change (∑ j,d j • W j)=X.val
  exact hd

set_option pp.fullNames true
#print axioms low_support_inactive_normal_span
#print axioms bankMap_subtype_surjective
end M3Integration
