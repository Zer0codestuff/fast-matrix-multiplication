import EvalPlaneCommonImage
import MMRank.GenericMatrixDirections
/-! For every independent literal matrix pair, projection modulo a
generic column line is still independent. Three standard row banks
are direct, so at least one standard choice has injective projection
on the pair. No rank-one pencil classification is needed. -/
open scoped BigOperators Matrix
namespace M3Foundation
variable {K : Type*} [Field K] [Infinite K]
abbrev WedgeCoord := Fin 3×Fin 3×Fin 3

def columnWedge (eta : Fin 3→K) : Matrix (Fin 3) (Fin 3) K→ₗ[K] (WedgeCoord→K) where
  toFun X i := eta i.1*X i.2.1 i.2.2-eta i.2.1*X i.1 i.2.2
  map_add' X Y := by funext i; simp [Matrix.add_apply]; ring
  map_smul' c X := by funext i; simp [Matrix.smul_apply,smul_eq_mul]; ring

theorem standard_columnWedge_zero_outside (p : Fin 3) (X : Matrix (Fin 3) (Fin 3) K)
    (hx : columnWedge (Pi.single p (1:K)) X=0) (r s : Fin 3) (hr : r≠p) : X r s=0 := by
  have he := congrFun hx (p,r,s)
  simpa [columnWedge,Pi.single_apply,hr] using he

theorem independent_pair_some_standard_wedge (A B : Matrix (Fin 3) (Fin 3) K)
    (hAB : LinearIndependent K (![A,B]:Fin 2→Matrix (Fin 3) (Fin 3) K)) :
    ∃ p : Fin 3,LinearIndependent K
      (![columnWedge (Pi.single p (1:K)) A,columnWedge (Pi.single p (1:K)) B]:Fin 2→WedgeCoord→K) := by
  classical
  by_contra! hbad
  let v : Fin 2→Matrix (Fin 3) (Fin 3) K := ![A,B]
  have hrel (p:Fin 3) : ∃ c : Fin 2→K, c≠0∧(∑ i,c i•columnWedge (Pi.single p (1:K)) (v i))=0 := by
    by_contra! hn
    have he : LinearIndependent K (fun i:Fin 2=>columnWedge (Pi.single p (1:K)) (v i)) := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hc i
      by_contra hi
      have hcn : c≠0 := by intro hz; exact hi (congrFun hz i)
      exact hn c hcn hc
    apply hbad p
    convert he using 1
    funext i; fin_cases i <;> rfl
  choose c hc hcz using hrel
  let X : Fin 3→Matrix (Fin 3) (Fin 3) K := fun p=>∑ i,c p i•v i
  have hX0 (p:Fin 3) : X p≠0 := by
    intro hx
    apply hc p
    funext i
    exact (Fintype.linearIndependent_iff.mp hAB) (c p) hx i
  have hproj (p:Fin 3) : columnWedge (Pi.single p (1:K)) (X p)=0 := by
    simp only [X,map_sum,map_smul,hcz]
  have hsupport (p r s:Fin 3) (hr:r≠p) : X p r s=0 := standard_columnWedge_zero_outside p (X p) (hproj p) r s hr
  have hentry (p:Fin 3) : ∃ s : Fin 3,X p p s≠0 := by
    by_contra! hh
    apply hX0 p
    ext r s
    by_cases hr:r=p
    · subst r
      exact hh s
    · exact hsupport p r s hr
  have hLI : LinearIndependent K X := by
    apply Fintype.linearIndependent_iff.mpr
    intro d hd p
    obtain ⟨s,hs⟩ := hentry p
    have hh := congrFun (congrFun hd p) s
    change (∑ i,d i•X i) p s=0 at hh
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at hh
    rw [Finset.sum_eq_single p] at hh
    · exact (mul_eq_zero.mp hh).resolve_right hs
    · intro r hr hrp
      rw [hsupport r p s hrp.symm,mul_zero]
    · simp
  have hle : Submodule.span K (Set.range X)≤Submodule.span K (Set.range v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  have he := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hLI,finrank_span_eq_card hAB,Fintype.card_fin,Fintype.card_fin] at he
  omega

theorem independent_pair_minor_nonzero (a b : WedgeCoord→K)
    (h : LinearIndependent K (![a,b]:Fin 2→WedgeCoord→K)) :
    ∃ i j : WedgeCoord,a i*b j-a j*b i≠0 := by
  classical
  have ha : a≠0 := h.ne_zero (0:Fin 2)
  obtain ⟨i,hi⟩:= M3Pointcap.exists_nonzero_coord ha
  by_contra! hh
  have he : (b i/a i)•a=b := by
    funext j
    change (b i/a i)*a j=b j
    field_simp [hi]
    linear_combination -(hh i j)
  exact (LinearIndependent.pair_iff' ha).mp h _ he

theorem pair_minor_nonzero_independent (a b : WedgeCoord→K) (i j : WedgeCoord)
    (h : a i*b j-a j*b i≠0) : LinearIndependent K (![a,b]:Fin 2→WedgeCoord→K) := by
  have ha : a≠0 := by intro he; simp [he] at h
  apply (LinearIndependent.pair_iff' ha).mpr
  intro c he
  apply h
  have h0 := congrFun he i
  have h1 := congrFun he j
  change c*a i=b i at h0
  change c*a j=b j at h1
  rw [← h0,← h1]
  ring

#print axioms independent_pair_some_standard_wedge
#print axioms independent_pair_minor_nonzero
end M3Foundation
