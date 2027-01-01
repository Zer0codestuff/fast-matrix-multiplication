import DyadTwoDimensional
import CNoConicProof07

/-! Exact classification of a critical rank≤3 product: zero, a
fixed top direction, a fixed star direction, a split two-dyad
pencil, or rank three. The split basis is chosen from the literal
labels, never from an abstract tensor visualization. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

def literalDyadSpan (u v:I→Vec2 K):Submodule K (Mat2 K):=Submodule.span K (Set.range (fun i=>dyad2 (u i) (v i)))

def CommonTopDirection (u v:I→Vec2 K):Prop:=∃a:Vec2 K,a≠0∧∀i:I,v i≠0→u i∈K∙a

def CommonStarDirection (u v:I→Vec2 K):Prop:=∃b:Vec2 K,b≠0∧∀i:I,u i≠0→v i∈K∙b

def SplitProduct (u v:I→Vec2 K):Prop:=∃i j:I,
    u i≠0 ∧ v i≠0 ∧ u j∉K∙u i ∧ v j∉K∙v i ∧
      ∀k:I,dyad2 (u k) (v k)∈K∙dyad2 (u i) (v i) ∨ dyad2 (u k) (v k)∈K∙dyad2 (u j) (v j)

theorem literalDyadSpan_univ (u v:I→Vec2 K):
    labelSpan (K:=K) (fun i=>dyad2 (u i) (v i)) (Finset.univ:Finset I)=literalDyadSpan u v:=by
  unfold labelSpan literalDyadSpan
  congr 1
  ext x;constructor
  · rintro ⟨i,rfl⟩;exact ⟨i.val,rfl⟩
  · rintro ⟨i,rfl⟩;exact ⟨⟨i,Finset.mem_univ _⟩,rfl⟩

theorem labelSpan_singleton_eq (w:I→Mat2 K) (i:I):labelSpan (K:=K) w {i}=K∙w i:=by
  unfold labelSpan
  congr 1
  ext M;constructor
  · rintro ⟨j,rfl⟩
    have he:j.val=i:=Finset.mem_singleton.mp j.property
    change w j.val∈({w i}:Set (Mat2 K))
    rw [he];simp
  · intro hm
    have he:M=w i:=by simpa using hm
    exact ⟨⟨i,by simp⟩,he.symm⟩

theorem labelSpan_pair_eq (w:I→Mat2 K) (i j:I):labelSpan (K:=K) w {i,j}=Submodule.span K ({w i,w j}:Set (Mat2 K)):=by
  unfold labelSpan
  congr 1
  ext M;constructor
  · rintro ⟨k,rfl⟩
    have he:k.val=i∨k.val=j:=by
      have hk:k.val∈({i,j}:Finset I):=k.property
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hk
    rcases he with he|he <;>simp [he]
  · intro hm
    have he:M=w i∨M=w j:=by simpa using hm
    rcases he with he|he
    · exact ⟨⟨i,by simp⟩,he.symm⟩
    · exact ⟨⟨j,by simp⟩,he.symm⟩

theorem rankzero_product (u v:I→Vec2 K) (h:Module.finrank K (literalDyadSpan u v)=0):
    ∀i:I,u i=0∨v i=0:=by
  have hz:literalDyadSpan u v=⊥:=Submodule.finrank_eq_zero.mp h
  intro i
  have hm:dyad2 (u i) (v i)∈literalDyadSpan u v:=Submodule.subset_span ⟨i,rfl⟩
  rw [hz] at hm
  exact (dyad2_zero_iff _ _).mp (by simpa using hm)

theorem rankone_product_common_top (u v:I→Vec2 K) (h:Module.finrank K (literalDyadSpan u v)=1):CommonTopDirection u v:=by
  classical
  let w:I→Mat2 K:=fun i=>dyad2 (u i) (v i)
  obtain ⟨B,hB,hli,hspan⟩:=M3NoConic.literal_basis_subset (K:=K) w Finset.univ
  have hc:=finrank_span_eq_card hli
  change Module.finrank K (labelSpan (K:=K) w B)=Fintype.card {i // i∈B} at hc
  rw [hspan,literalDyadSpan_univ u v,h,Fintype.card_coe] at hc
  obtain ⟨i,hi⟩:=Finset.card_eq_one.mp hc.symm
  have hspan':K∙w i=literalDyadSpan u v:=by
    rw [←labelSpan_singleton_eq,←hi,hspan,literalDyadSpan_univ u v]
  have hwi:w i≠0:=hli.ne_zero ⟨i,hi.symm ▸ (Finset.mem_singleton_self i)⟩
  have hu:u i≠0:=fun he=>hwi ((dyad2_zero_iff _ _).mpr (Or.inl he))
  refine ⟨u i,hu,?_⟩
  intro j hvj
  have hm:w j∈K∙w i:=by rw [hspan']; exact Submodule.subset_span ⟨j,rfl⟩
  apply dyad2_left_from_span (u i) (v i) (u i) (v i) (u j) (v j) hvj (Submodule.subset_span (by simp))
  exact (Submodule.span_mono (by intro x hx;simpa using hx)) hm

theorem ranktwo_product_classify (u v:I→Vec2 K) (h:Module.finrank K (literalDyadSpan u v)=2):
    CommonTopDirection u v∨CommonStarDirection u v∨SplitProduct u v:=by
  classical
  let w:I→Mat2 K:=fun i=>dyad2 (u i) (v i)
  obtain ⟨B,hB,hli,hspan⟩:=M3NoConic.literal_basis_subset (K:=K) w Finset.univ
  have hc:=finrank_span_eq_card hli
  change Module.finrank K (labelSpan (K:=K) w B)=Fintype.card {i // i∈B} at hc
  rw [hspan,literalDyadSpan_univ u v,h,Fintype.card_coe] at hc
  obtain ⟨i,j,hij,hijB⟩:=Finset.card_eq_two.mp hc.symm
  have him:i∈B:=by rw [hijB];simp
  have hjm:j∈B:=by rw [hijB];simp
  have hwi:w i≠0:=hli.ne_zero ⟨i,him⟩
  have hu:u i≠0:=fun he=>hwi ((dyad2_zero_iff _ _).mpr (Or.inl he))
  have hv:v i≠0:=fun he=>hwi ((dyad2_zero_iff _ _).mpr (Or.inr he))
  have hw:Submodule.span K ({w i,w j}:Set (Mat2 K))=literalDyadSpan u v:=by
    rw [←labelSpan_pair_eq,←hijB,hspan,literalDyadSpan_univ u v]
  have hmem(k:I):w k∈Submodule.span K ({w i,w j}:Set (Mat2 K)):=by
    rw [hw];exact Submodule.subset_span ⟨k,rfl⟩
  by_cases huj:u j∈K∙u i
  · exact Or.inl ⟨u i,hu,fun k hvk=>dyad2_left_from_span _ _ _ _ _ _ hvk huj (hmem k)⟩
  · by_cases hvj:v j∈K∙v i
    · exact Or.inr (Or.inl ⟨v i,hv,fun k huk=>dyad2_right_from_span _ _ _ _ _ _ huk hvj (hmem k)⟩)
    · exact Or.inr (Or.inr ⟨i,j,hu,hv,huj,hvj,fun k=>dyad2_split_lines _ _ _ _ _ _ hu hv huj hvj (hmem k)⟩)

theorem product_rank_cases (u v:I→Vec2 K) (h:Module.finrank K (literalDyadSpan u v)≤3):
    (∀i:I,u i=0∨v i=0)∨CommonTopDirection u v∨CommonStarDirection u v∨SplitProduct u v∨Module.finrank K (literalDyadSpan u v)=3:=by
  by_cases h0:Module.finrank K (literalDyadSpan u v)=0
  · exact Or.inl (rankzero_product u v h0)
  · by_cases h1:Module.finrank K (literalDyadSpan u v)=1
    · exact Or.inr (Or.inl (rankone_product_common_top u v h1))
    · by_cases h2:Module.finrank K (literalDyadSpan u v)=2
      · rcases ranktwo_product_classify u v h2 with ht|hs|hd
        · exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr (Or.inl hs))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))

#print axioms rankzero_product
#print axioms rankone_product_common_top
#print axioms ranktwo_product_classify
#print axioms product_rank_cases
end M3TwoTriangle
