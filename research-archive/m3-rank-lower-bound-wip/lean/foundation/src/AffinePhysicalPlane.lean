import ChainNodes
import NormalizedMask
/-! The affine mask law is equivalent to literal physical directions in
one plane, with three distinct projective directions guaranteed. -/
open scoped BigOperators Matrix
namespace M3Pointcap
open M3Foundation
variable {K P I : Type*} [Field K] [Fintype P] [Fintype I]

theorem normalized_nodes_not_proportional (a : I→P→K) (u₀ uₘ : P→K) (m : I→K)
    (h1 : ∀ i,dotProduct u₀ (a i)=1) (hm : ∀ i,dotProduct uₘ (a i)=m i)
    (i j : I) (hij : m i≠m j) : a j∉K ∙ a i := by
  intro he
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
  have hh := congrArg (dotProduct u₀) hc
  rw [dotProduct_smul,h1,h1] at hh
  change c*1=1 at hh
  have hc1 : c=1 := by simpa using hh
  rw [hc1,one_smul] at hc
  apply hij
  rw [← hm,← hm,hc]

theorem affine_physical_plane (a : I→P→K) (u₀ uₘ : P→K) (m v : I→K)
    (h1 : ∀ i,dotProduct u₀ (a i)=1) (hm : ∀ i,dotProduct uₘ (a i)=m i)
    (hcard : 2<(activeNodes m v).card)
    (haff : ∀ u,∃ c d : K,∀ i,v i≠0→dotProduct u (a i)=c*m i+d) :
    ∃ i j k : I, v i≠0 ∧ v j≠0 ∧ v k≠0 ∧ m i≠m j ∧ m i≠m k ∧ m j≠m k ∧
      Module.finrank K ((K ∙ a i)⊔(K ∙ a j) : Submodule K (P→K))=2 ∧
      (∀ l,v l≠0→a l∈(K ∙ a i)⊔(K ∙ a j)) ∧
      ∃ c d : K,c≠0 ∧ d≠0 ∧ a k=c • a i+d • a j := by
  classical
  have hn : 1<(activeNodes m v).card := by omega
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hn
  have hsub : ({x,y} : Finset K)⊆activeNodes m v := by intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption
  have hre : 0<((activeNodes m v)\{x,y}).card := by
    rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hsub]
    have hc : ({x,y} : Finset K).card=2 := by simp [hxy]
    omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hre
  have hzn := (Finset.mem_sdiff.mp hz).1
  have hzx : z≠x := fun he => (Finset.mem_sdiff.mp hz).2 (by simp [he])
  have hzy : z≠y := fun he => (Finset.mem_sdiff.mp hz).2 (by simp [he])
  obtain ⟨i,hi,hxi⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,hyj⟩ := Finset.mem_image.mp hy
  obtain ⟨k,hk,hzk⟩ := Finset.mem_image.mp hzn
  have hij : m i≠m j := by simpa [hxi,hyj] using hxy
  have hik : m i≠m k := by simpa [hxi,hzk] using Ne.symm hzx
  have hjk : m j≠m k := by simpa [hyj,hzk] using Ne.symm hzy
  have hvi := (mem_wordSupport _ _).mp hi
  have hvj := (mem_wordSupport _ _).mp hj
  have hvk := (mem_wordSupport _ _).mp hk
  have ha0 : a i≠0 := by
    intro he
    have hh := h1 i
    rw [he,dotProduct_zero] at hh
    exact zero_ne_one hh
  have hnp := normalized_nodes_not_proportional a u₀ uₘ m h1 hm i j hij
  have hdim : Module.finrank K ((K ∙ a i)⊔(K ∙ a j) : Submodule K (P→K))=2 := by
    rw [Submodule.finrank_sup_span_singleton hnp,finrank_span_singleton ha0]
  have he (l : I) (hl : v l≠0) :
      a l=((m j-m l)/(m j-m i)) • a i+((m l-m i)/(m j-m i)) • a j := by
    funext p
    obtain ⟨c,d,he⟩ := haff (Pi.single p 1)
    have hi' := he i hvi
    have hj' := he j hvj
    have hl' := he l hl
    rw [single_dotProduct,one_mul] at hi' hj' hl'
    change a l p=(m j-m l)/(m j-m i)*a i p+(m l-m i)/(m j-m i)*a j p
    rw [hi',hj',hl']
    field_simp [sub_ne_zero.mpr (Ne.symm hij)]
    ring
  refine ⟨i,j,k,hvi,hvj,hvk,hij,hik,hjk,hdim,?_,(m j-m k)/(m j-m i),(m k-m i)/(m j-m i),?_,?_,he k hvk⟩
  · intro l hl
    rw [he l hl]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · exact div_ne_zero (sub_ne_zero.mpr hjk) (sub_ne_zero.mpr (Ne.symm hij))
  · exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hik)) (sub_ne_zero.mpr (Ne.symm hij))

#print axioms normalized_nodes_not_proportional
#print axioms affine_physical_plane
end M3Pointcap
