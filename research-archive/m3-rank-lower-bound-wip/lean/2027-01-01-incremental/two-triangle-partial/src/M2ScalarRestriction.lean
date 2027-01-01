import TwoTriangleCoreMixed
import M2ScalarRigidity

/-! Discard a genuinely zero core term, not merely a vanishing
scalar or a vanishing 2×2 projection. This is the exact restricted
core rigidity interface used by the inactive/no-visible cases. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

namespace M2ScalarDecomposition
variable (D:M2ScalarDecomposition (K:=K) (I:=I))

def zeroTerm (i:I):Prop:=(D.T.U i=0∧D.a i=0)∨(D.T.V i=0∧D.b i=0)∨(D.T.W i=0∧D.c i=0)

theorem sum_onFinset (G:Finset I) (f:I→K) (hz:∀i∉G,f i=0):
    ∑i:↥G,f i.val=∑i:I,f i:=by
  rw [←Finset.sum_subtype G (fun _=>Iff.rfl) f]
  exact Finset.sum_subset (Finset.subset_univ G) (fun i _ hi=>hz i hi)

def restrict (G:Finset I) (hz:∀i∉G,D.zeroTerm i):M2ScalarDecomposition (K:=K) (I:=↥G) where
  T:=D.T.onFinset G
  exact:=D.exact.onFinset G (by
    intro i hi p q q' s s' p'
    rcases hz i hi with he|he|he <;>simp [he.1])
  a:=fun i=>D.a i.val
  b:=fun i=>D.b i.val
  c:=fun i=>D.c i.val
  u₀:=by
    intro q s s' p'
    change (∑i:↥G,D.a i.val*D.T.V i.val q s*D.T.W i.val s' p')=0
    rw [sum_onFinset G (fun i:I=>D.a i*D.T.V i q s*D.T.W i s' p') (by intro i hi;rcases hz i hi with he|he|he <;>simp [he.1,he.2])]
    exact D.u₀ q s s' p'
  v₀:=by
    intro p q s' p'
    change (∑i:↥G,D.T.U i.val p q*D.b i.val*D.T.W i.val s' p')=0
    rw [sum_onFinset G (fun i:I=>D.T.U i p q*D.b i*D.T.W i s' p') (by intro i hi;rcases hz i hi with he|he|he <;>simp [he.1,he.2])]
    exact D.v₀ p q s' p'
  w₀:=by
    intro p q q' s
    change (∑i:↥G,D.T.U i.val p q*D.T.V i.val q' s*D.c i.val)=0
    rw [sum_onFinset G (fun i:I=>D.T.U i p q*D.T.V i q' s*D.c i) (by intro i hi;rcases hz i hi with he|he|he <;>simp [he.1,he.2])]
    exact D.w₀ p q q' s
  uv₀:=by
    intro s' p'
    change (∑i:↥G,D.a i.val*D.b i.val*D.T.W i.val s' p')=0
    rw [sum_onFinset G (fun i:I=>D.a i*D.b i*D.T.W i s' p') (by intro i hi;rcases hz i hi with he|he|he <;>simp [he.1,he.2])]
    exact D.uv₀ s' p'
  vw₀:=by
    intro p q
    change (∑i:↥G,D.T.U i.val p q*D.b i.val*D.c i.val)=0
    rw [sum_onFinset G (fun i:I=>D.T.U i p q*D.b i*D.c i) (by intro i hi;rcases hz i hi with he|he|he <;>simp [he.1,he.2])]
    exact D.vw₀ p q
  wu₀:=by
    intro q s
    change (∑i:↥G,D.a i.val*D.T.V i.val q s*D.c i.val)=0
    rw [sum_onFinset G (fun i:I=>D.a i*D.T.V i q s*D.c i) (by intro i hi;rcases hz i hi with he|he|he <;>simp [he.1,he.2])]
    exact D.wu₀ q s
  scalar:=by
    change (∑i:↥G,D.a i.val*D.b i.val*D.c i.val)≠0
    rw [sum_onFinset G (fun i:I=>D.a i*D.b i*D.c i) (by intro i hi;rcases hz i hi with he|he|he <;>simp [he.2])]
    exact D.scalar

theorem rank_of_nonzero_core_terms (G:Finset I) (hz:∀i∉G,D.zeroTerm i):8≤G.card:=by
  have he:8≤Fintype.card ↥G:=(D.restrict G hz).m2Scalar_rank_ge_eight
  rwa [Fintype.card_coe] at he

theorem optimal_restricted_scalar (G:Finset I) (hz:∀i∉G,D.zeroTerm i) (hG:G.card≤8):
    ∃p∈G,D.a p*D.b p*D.c p≠0∧∀q∈G,q≠p→D.a q=0∧D.b q=0∧D.c q=0:=by
  have hI:Fintype.card ↥G≤8:=by rw [Fintype.card_coe];exact hG
  obtain ⟨p,hp,hzero⟩:=(D.restrict G hz).optimal_scalar_unique hI
  refine ⟨p.val,p.property,hp,?_⟩
  intro q hq hqp
  exact hzero ⟨q,hq⟩ (fun he=>hqp (congrArg Subtype.val he))

end M2ScalarDecomposition

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)
local notation "CR" => M3Foundation.TwoTriangle.coreRead

theorem core_zero_term (i:Fin 10) (hz:CR (D.R.U i)=0∨CR (D.R.V i)=0∨CR (D.R.W i)=0):
    D.coreScalarDecomposition.zeroTerm i:=by
  change (coreM2 (CR (D.R.U i))=0∧CR (D.R.U i) 1=0)∨
    (coreM2 (CR (D.R.V i))=0∧CR (D.R.V i) 1=0)∨
    (coreM2 (CR (D.R.W i))=0∧CR (D.R.W i) 1=0)
  rcases hz with h|h|h
  · left;rw [h];simp [coreM2] <;>ext p q <;>fin_cases p <;>fin_cases q <;>rfl
  · right;left;rw [h];simp [coreM2] <;>ext p q <;>fin_cases p <;>fin_cases q <;>rfl
  · right;right;rw [h];simp [coreM2] <;>ext p q <;>fin_cases p <;>fin_cases q <;>rfl

theorem core_support_ge_eight (G:Finset (Fin 10)) (hz:∀i∉G,CR (D.R.U i)=0∨CR (D.R.V i)=0∨CR (D.R.W i)=0):
    8≤G.card:=D.coreScalarDecomposition.rank_of_nonzero_core_terms G (fun i hi=>D.core_zero_term i (hz i hi))

theorem core_support_optimal_scalar (G:Finset (Fin 10)) (hz:∀i∉G,CR (D.R.U i)=0∨CR (D.R.V i)=0∨CR (D.R.W i)=0)
    (hG:G.card≤8):∃p∈G,D.coreScU p*D.coreScV p*D.coreScW p≠0∧
      ∀q∈G,q≠p→D.coreScU q=0∧D.coreScV q=0∧D.coreScW q=0:=
  D.coreScalarDecomposition.optimal_restricted_scalar G (fun i hi=>D.core_zero_term i (hz i hi)) hG

end ExactTriangleChart
#print axioms M2ScalarDecomposition.restrict
#print axioms ExactTriangleChart.core_support_ge_eight
#print axioms ExactTriangleChart.core_support_optimal_scalar
end M3TwoTriangle
