import TwoTriangleNormalTester

/-! The exact dimension of the normalized physical test section
supported on J is |J| minus the rank of the restricted Gale code.
The proof is the finite coordinate zero-extension identification and
dual annihilator dimension; it handles rank-zero/coloops and rank-one
Gale groups uniformly. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Native M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
variable {I:Type*} [Fintype I] [DecidableEq I]

def restrictWord (J:Finset I):(I→K)→ₗ[K]({i // i∈J}→K) where
  toFun f i:=f i
  map_add' f g:=rfl
  map_smul' t f:=rfl

def extendWord (J:Finset I):({i // i∈J}→K)→ₗ[K](I→K) where
  toFun f i:=if hi:i∈J then f ⟨i,hi⟩ else 0
  map_add' f g:=by funext i;by_cases hi:i∈J <;>simp [hi]
  map_smul' t f:=by funext i;by_cases hi:i∈J <;>simp [hi]

def coordinateSupport (J:Finset I):Submodule K (I→K):=(extendWord J (K:=K)).range

theorem extendWord_restrict (J:Finset I) (f:{i // i∈J}→K):
    restrictWord J (extendWord J f)=f:=by
  funext i;simp [restrictWord,extendWord,i.property]

theorem extendWord_injective (J:Finset I):Function.Injective (extendWord J (K:=K)):=by
  intro f g he
  simpa only [extendWord_restrict] using congrArg (restrictWord J) he

theorem coordinateSupport_iff (J:Finset I) (w:I→K):
    w∈coordinateSupport J↔∀i∉J,w i=0:=by
  constructor
  · rintro ⟨f,rfl⟩ i hi
    simp [extendWord,hi]
  · intro h
    refine ⟨restrictWord J w,?_⟩
    funext i
    by_cases hi:i∈J <;>simp [extendWord,restrictWord,hi,h i]

theorem extendWord_dot (J:Finset I) (f:{i // i∈J}→K) (d:I→K):
    dotProduct (extendWord J f) d=dotProduct f (restrictWord J d):=by
  classical
  calc
    _ = ∑ i∈J,extendWord J f i*d i:=by
      symm
      apply Finset.sum_subset (Finset.subset_univ J)
      intro i _ hi
      simp [extendWord,hi]
    _ = _:=by
      rw [dotProduct]
      rw [Finset.sum_subtype J (fun _=>Iff.rfl) (fun i:I=>extendWord J f i*d i)]
      apply Finset.sum_congr rfl
      intro i _
      simp [extendWord,restrictWord,i.property]

theorem laneAnnihilator_iff (D:Submodule K (I→K)) (w:I→K):
    w∈laneAnnihilator D↔∀d∈D,dotProduct w d=0:=
  Submodule.mem_dualAnnihilator (dotLin w)

theorem supported_annihilator_map (D:Submodule K (I→K)) (J:Finset I):
    (laneAnnihilator (D.map (restrictWord J))).map (extendWord J)=
      coordinateSupport J⊓laneAnnihilator D:=by
  classical
  apply le_antisymm
  · rintro w ⟨f,hf,rfl⟩
    refine ⟨⟨f,rfl⟩,(laneAnnihilator_iff _ _).mpr ?_⟩
    intro d hd
    rw [extendWord_dot]
    exact (laneAnnihilator_iff _ _).mp hf _ ⟨d,hd,rfl⟩
  · intro w hw
    obtain ⟨f,hf⟩:=hw.1
    refine ⟨f,(laneAnnihilator_iff _ _).mpr ?_,hf⟩
    intro v hv
    obtain ⟨d,hd,rfl⟩:=hv
    rw [←extendWord_dot,hf]
    exact (laneAnnihilator_iff _ _).mp hw.2 d hd

theorem supported_annihilator_dim (D:Submodule K (I→K)) (J:Finset I):
    Module.finrank K ↥(coordinateSupport J⊓laneAnnihilator D)+
      Module.finrank K (D.map (restrictWord J))=J.card:=by
  have he:=laneAnnihilator_finrank (D.map (restrictWord J))
  have hr:Module.finrank K (laneAnnihilator (D.map (restrictWord J)))=
      Module.finrank K ↥(coordinateSupport J⊓laneAnnihilator D):=by
    rw [←supported_annihilator_map]
    exact (Submodule.equivMapOfInjective _ (extendWord_injective J) _).finrank_eq
  rw [hr,Fintype.card_coe] at he
  exact he

theorem restriction_rank_one_of_formula (D:Submodule K (I→K)) (J:Finset I)
    (w:{i // i∈J}→K) (hw:w≠0) (f:D→ₗ[K]K) (hf:f≠0)
    (h:∀d:D,restrictWord J d.val=f d • w):
    Module.finrank K (D.map (restrictWord J))=1:=by
  have he:D.map (restrictWord J)=K∙w:=by
    apply le_antisymm
    · rintro x ⟨d,hd,rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨f ⟨d,hd⟩,(h ⟨d,hd⟩).symm⟩
    · apply (Submodule.span_singleton_le_iff_mem w _).mpr
      obtain ⟨d,hd⟩:=nonzeroForm_surjective f hf 1
      refine ⟨d.val,d.property,?_⟩
      rw [h d,hd,one_smul]
  rw [he,finrank_span_singleton hw]

variable {X:Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable {b:X→ₗ[K](I→K)}

theorem normalized_section_dim (N:TestNormalizer b) (D:Submodule K (I→K))
    (hD:b.range=laneAnnihilator D) (J:Finset I):
    Module.finrank K (N.testSection (coordinateSupport J))+
      Module.finrank K (D.map (restrictWord J))=J.card:=by
  rw [N.section_finrank,hD]
  exact supported_annihilator_dim D J

theorem normalized_rank_one_group_dim (N:TestNormalizer b) (D:Submodule K (I→K))
    (hD:b.range=laneAnnihilator D) (J:Finset I)
    (hJ:Module.finrank K (D.map (restrictWord J))=1):
    Module.finrank K (N.testSection (coordinateSupport J))=J.card-1:=by
  have h:=normalized_section_dim N D hD J
  rw [hJ] at h
  omega

#print axioms supported_annihilator_dim
#print axioms restriction_rank_one_of_formula
#print axioms normalized_section_dim
#print axioms normalized_rank_one_group_dim
end M3TwoTriangle
