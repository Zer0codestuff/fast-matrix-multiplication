import SecondExactResponseFibres
import SmallQuadricNet
/-! Project native second-response space to a subspace of the conductor.
Each high fibre annihilated by that restriction consumes its full
literal dimension. Two distinct evaluation lines consume direct sums. -/
namespace M3Foundation
open Module
variable {K Z S : Type*} [Field K] [AddCommGroup Z] [Module K Z] [Module.Finite K Z]
variable [Fintype S]

noncomputable def restrictResponse (X:Submodule K Z) :
    (Z→ₗ[K](S→K))→ₗ[K](X→ₗ[K](S→K)) where
  toFun f:=f.comp X.subtype
  map_add' f g:=by ext x s;rfl
  map_smul' c f:=by ext x s;rfl

theorem restrictResponse_word (X:Submodule K Z) (b:Z→ₗ[K]K) (a:S→K) :
    restrictResponse X (responseWordEmbed b a)=responseWordEmbed (b.comp X.subtype) a := rfl

theorem responseWordEmbed_injective (b:Z→ₗ[K]K) (hb:b≠0) :
    Function.Injective (responseWordEmbed (S:=S) b) := by
  have hz:∃ z:Z,b z≠0 := by
    by_contra! hbad
    exact hb (LinearMap.ext hbad)
  obtain ⟨z,hz⟩:=hz
  intro a a' he
  have hh:=congrArg (fun f:Z→ₗ[K](S→K)=>f z) he
  change b z•a=b z•a' at hh
  funext s
  exact mul_left_cancel₀ hz (congrFun hh s)

theorem responseWordEmbed_disjoint (b c:Z→ₗ[K]K) (hb:b≠0) (hc:c≠0)
    (hbc:c∉K∙b) (A B:Submodule K (S→K)) :
    Disjoint (A.map (responseWordEmbed b)) (B.map (responseWordEmbed c)) := by
  apply disjoint_iff_inf_le.mpr
  intro f hf
  obtain ⟨a,ha,ha'⟩ := hf.1
  obtain ⟨d,hd,hd'⟩ := hf.2
  by_cases ha0:a=0
  · simpa [ha0,map_zero] using ha'.symm
  obtain ⟨s,hs⟩:=M3Pointcap.exists_nonzero_coord ha0
  have he:responseWordEmbed b a=responseWordEmbed c d:=ha'.trans hd'.symm
  have hE (z:Z):b z*a s=c z*d s := by
    have hh:=congrArg (fun f:Z→ₗ[K](S→K)=>f z s) he
    exact hh
  have hd0:d s≠0 := by
    intro hz
    apply hb
    apply LinearMap.ext
    intro z
    exact (mul_eq_zero.mp (by simpa [hz] using hE z)).resolve_right hs
  apply False.elim
  apply hbc
  refine Submodule.mem_span_singleton.mpr ⟨a s/d s,?_⟩
  apply LinearMap.ext
  intro z
  change a s/d s*b z=c z
  field_simp [hd0]
  linear_combination hE z

theorem responseFibre_map_dim (R:Submodule K (Z→ₗ[K](S→K))) (b:Z→ₗ[K]K) (hb:b≠0) :
    Module.finrank K ((responseFibre R b).map (responseWordEmbed b))=Module.finrank K (responseFibre R b) :=
  (Submodule.equivMapOfInjective _ (responseWordEmbed_injective b hb) _).finrank_eq.symm

theorem restriction_rank_budget_one (R:Submodule K (Z→ₗ[K](S→K))) (X:Submodule K Z)
    (b:Z→ₗ[K]K) (hb:b≠0) (hX:∀ z:X,b z.val=0) :
    Module.finrank K (R.map (restrictResponse X))+Module.finrank K (responseFibre R b)≤Module.finrank K R := by
  let f:= (restrictResponse (S:=S) X).comp R.subtype
  have hR:f.range=R.map (restrictResponse X):=by rw [LinearMap.range_comp,Submodule.range_subtype]
  let A:=(responseFibre R b).map (responseWordEmbed b)
  have hA:A≤f.ker.map R.subtype := by
    rintro a ⟨v,hv,rfl⟩
    refine ⟨⟨responseWordEmbed b v,hv⟩,?_,rfl⟩
    change restrictResponse X (responseWordEmbed b v)=0
    rw [restrictResponse_word]
    ext z s
    simp [responseWordEmbed,hX z]
  have hdA:=Submodule.finrank_mono hA
  rw [←(Submodule.equivMapOfInjective R.subtype Subtype.val_injective f.ker).finrank_eq] at hdA
  change Module.finrank K ((responseFibre R b).map (responseWordEmbed b))≤Module.finrank K f.ker at hdA
  rw [responseFibre_map_dim R b hb] at hdA
  have hdim := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=R) (V₂:=(X→ₗ[K](S→K))) f
  rw [hR] at hdim
  omega

theorem restriction_rank_budget_two (R:Submodule K (Z→ₗ[K](S→K))) (X:Submodule K Z)
    (b c:Z→ₗ[K]K) (hb:b≠0) (hc:c≠0) (hbc:c∉K∙b)
    (hX:∀ z:X,b z.val=0) (hY:∀ z:X,c z.val=0) :
    Module.finrank K (R.map (restrictResponse X))+Module.finrank K (responseFibre R b)+
      Module.finrank K (responseFibre R c)≤Module.finrank K R := by
  let f:= (restrictResponse (S:=S) X).comp R.subtype
  have hR:f.range=R.map (restrictResponse X):=by rw [LinearMap.range_comp,Submodule.range_subtype]
  let A:=(responseFibre R b).map (responseWordEmbed b)
  let B:=(responseFibre R c).map (responseWordEmbed c)
  have hA:A≤f.ker.map R.subtype := by
    rintro a ⟨v,hv,rfl⟩
    refine ⟨⟨responseWordEmbed b v,hv⟩,?_,rfl⟩
    change restrictResponse X (responseWordEmbed b v)=0
    rw [restrictResponse_word];ext z s;simp [responseWordEmbed,hX z]
  have hB:B≤f.ker.map R.subtype := by
    rintro a ⟨v,hv,rfl⟩
    refine ⟨⟨responseWordEmbed c v,hv⟩,?_,rfl⟩
    change restrictResponse X (responseWordEmbed c v)=0
    rw [restrictResponse_word];ext z s;simp [responseWordEmbed,hY z]
  have hAB : Disjoint A B := responseWordEmbed_disjoint b c hb hc hbc _ _
  have hdAB:=Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hAB.eq_bot,finrank_bot,add_zero] at hdAB
  have hle:=Submodule.finrank_mono (sup_le hA hB)
  rw [←(Submodule.equivMapOfInjective R.subtype Subtype.val_injective f.ker).finrank_eq,hdAB] at hle
  change Module.finrank K ((responseFibre R b).map (responseWordEmbed b))+
    Module.finrank K ((responseFibre R c).map (responseWordEmbed c))≤Module.finrank K f.ker at hle
  rw [responseFibre_map_dim R b hb,responseFibre_map_dim R c hc] at hle
  have hdim := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=R) (V₂:=(X→ₗ[K](S→K))) f
  rw [hR] at hdim
  omega

#print axioms restriction_rank_budget_one
#print axioms restriction_rank_budget_two
end M3Foundation
