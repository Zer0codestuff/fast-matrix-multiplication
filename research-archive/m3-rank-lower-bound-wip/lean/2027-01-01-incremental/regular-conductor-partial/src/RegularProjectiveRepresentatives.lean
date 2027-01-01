import RegularDyadNormal
import DyadMDS
/-! Choose a finite maximal set of projective representatives.  A
rank-two normal identifies the left/right projected directions, so
three or fewer group dyads are independent by Sylvester. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Integration
variable {K J P R:Type*} [Field K] [IsAlgClosed K] [Fintype J] [DecidableEq J] [Fintype P] [Fintype R]

theorem nonprop_symmetric (a b:P→K) (ha:a≠0) (hb:b≠0) (hn:a∉K∙b): b∉K∙a:=by
  intro hh
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hh
  have ht0:t≠0:=by intro hz;rw [hz,zero_smul] at ht;exact hb ht.symm
  exact hn (Submodule.mem_span_singleton.mpr ⟨t⁻¹,by rw [←ht,smul_smul,inv_mul_cancel₀ ht0,one_smul]⟩)

theorem projective_representatives (b:J→P→K) (hb:∀ j,b j≠0) :
    ∃ S:Finset J,(∀ i∈S,∀ j∈S,i≠j→b i∉K∙b j)∧∀ i:J,∃ j∈S,b i∈K∙b j := by
  classical
  let Good:Finset (Finset J):=Finset.univ.filter fun S=>∀ i∈S,∀ j∈S,i≠j→b i∉K∙b j
  have hnon:Good.Nonempty:=⟨∅,by simp [Good]⟩
  obtain ⟨S,hS,hmax⟩:=Finset.exists_max_image Good Finset.card hnon
  have hprop:∀ i∈S,∀ j∈S,i≠j→b i∉K∙b j:=(Finset.mem_filter.mp hS).2
  refine ⟨S,hprop,fun i=>?_⟩
  by_contra! hn
  have hi:i∉S:=fun he=>hn i he (Submodule.mem_span_singleton_self _)
  have hgood:insert i S∈Good:=by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,fun j hj k hk hjk=>?_⟩
    rcases Finset.mem_insert.mp hj with he|hj
    · subst j
      rcases Finset.mem_insert.mp hk with he|hk
      · subst k
        exact False.elim (hjk rfl)
      · exact hn k hk
    · rcases Finset.mem_insert.mp hk with he|hk
      · subst k
        exact nonprop_symmetric (b i) (b j) (hb i) (hb j) (hn j hj)
      · exact hprop j hj k hk hjk
  have hh:=hmax (insert i S) hgood
  rw [Finset.card_insert_of_notMem hi] at hh
  omega

theorem pairwise_nonprop_three_dyads (a:J→P→K) (b:J→R→K) (hJ:Fintype.card J≤3)
    (ha:∀ i,a i≠0) (hb:∀ i,b i≠0)
    (hpa:∀ i j,i≠j→a i∉K∙a j) (hpb:∀ i j,i≠j→b i∉K∙b j) :
    LinearIndependent K (fun j=>Matrix.vecMulVec (a j) (b j)) := by
  classical
  have hap (i j:J) (hij:i≠j):LinearIndependent K (![a i,a j]:Fin 2→P→K):=by
    rw [LinearIndependent.pair_iff' (ha i)]
    intro t ht
    exact hpa j i hij.symm (Submodule.mem_span_singleton.mpr ⟨t,ht⟩)
  have hbp (i j:J) (hij:i≠j):LinearIndependent K (![b i,b j]:Fin 2→R→K):=by
    rw [LinearIndependent.pair_iff' (hb i)]
    intro t ht
    exact hpb j i hij.symm (Submodule.mem_span_singleton.mpr ⟨t,ht⟩)
  apply dyad_independent_of_rank_sum
  intro H hH
  have hH3:H.card≤3:=(Finset.card_le_univ H).trans (by simpa using hJ)
  have h1:=pair_rank_lower a ha hap H
  have h2:=pair_rank_lower b hb hbp H
  by_cases hm:H.card≤2
  · rw [Nat.min_eq_right hm] at h1 h2
    omega
  · rw [Nat.min_eq_left (by omega:2≤H.card)] at h1 h2
    omega

#print axioms projective_representatives
#print axioms pairwise_nonprop_three_dyads
end M3Atoms
