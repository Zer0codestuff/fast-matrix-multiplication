import SupportedTestSections

/-! Elementary dual-matroid projection rank identity (finite linear
algebra only). A pair of coordinate columns is parallel in the
relation code precisely when removal of that pair drops the primal
span by one (assuming each coordinate is represented nontrivially).
This supplies the common-top residual's complement-basis guard. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I X:Type*} [Field K] [Fintype I] [DecidableEq I]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]

def coeffRelation (u:I→X):Submodule K (I→K):=(bankMap (K:=K) u).ker

def complementSpan (u:I→X) (J:Finset I):Submodule K X:=
  Submodule.span K (Set.range fun i:{i // i∈Finset.univ\J}=>u i)

def kerRestrict (u:I→X) (J:Finset I):coeffRelation (K:=K) u→ₗ[K]({i // i∈J}→K):=
  (restrictWord J).comp (coeffRelation (K:=K) u).subtype

def restrictedBankMap (u:I→X) (J:Finset I):(↥J→K)→ₗ[K]X:=
  bankMap (K:=K) (fun i:↥J=>u i.val)

theorem bankMap_extendWord (u:I→X) (J:Finset I) (f:{i // i∈J}→K):
    bankMap (K:=K) u (extendWord J f)=restrictedBankMap (K:=K) u J f:=by
  change (∑ i:I,extendWord J f i • u i)=∑ i:{i // i∈J},f i • u i
  calc
    _=∑ i∈J,extendWord J f i • u i:=by
      symm;apply Finset.sum_subset (Finset.subset_univ J)
      intro i _ hi;simp [extendWord,hi]
    _=_:=by rw [Finset.sum_subtype J (fun _=>Iff.rfl) (fun i=>extendWord J f i • u i)]
            apply Finset.sum_congr rfl
            intro i _;simp [extendWord,i.property]

theorem relation_on_supported_complement (u:I→X) (J:Finset I):
    ((restrictedBankMap (K:=K) u (Finset.univ\J)).ker).map (extendWord (Finset.univ\J))=
      (coeffRelation (K:=K) u)⊓coordinateSupport (Finset.univ\J):=by
  apply le_antisymm
  · rintro w ⟨f,hf,rfl⟩
    refine ⟨?_,⟨f,rfl⟩⟩
    apply LinearMap.mem_ker.mpr
    rw [bankMap_extendWord]
    exact LinearMap.mem_ker.mp hf
  · intro w hw
    obtain ⟨f,hf⟩:=hw.2
    refine ⟨f,?_,hf⟩
    apply LinearMap.mem_ker.mpr
    rw [←bankMap_extendWord,hf]
    exact LinearMap.mem_ker.mp hw.1

theorem kerRestrict_map_ker_eq (u:I→X) (J:Finset I):
    (kerRestrict (K:=K) u J).ker.map (coeffRelation (K:=K) u).subtype=
      coeffRelation (K:=K) u⊓coordinateSupport (Finset.univ\J):=by
  apply le_antisymm
  · rintro w ⟨x,hx,rfl⟩
    refine ⟨x.property,(coordinateSupport_iff _ _).mpr ?_⟩
    intro i hi
    have hj:i∈J:=by simpa using hi
    have he:kerRestrict (K:=K) u J x=0:=LinearMap.mem_ker.mp hx
    exact congrFun he ⟨i,hj⟩
  · intro w hw
    refine ⟨⟨w,hw.1⟩,?_,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    exact (coordinateSupport_iff _ _).mp hw.2 i (by simp [i.property])

theorem kerRestrict_rank_formula (u:I→X) (J:Finset I):
    Module.finrank K (kerRestrict (K:=K) u J).range+
      Module.finrank K (Submodule.span K (Set.range u))=
      J.card+Module.finrank K (complementSpan (K:=K) u J):=by
  let H:=coeffRelation (K:=K) u
  let B:=restrictedBankMap (K:=K) u (Finset.univ\J)
  have he:Module.finrank K (kerRestrict (K:=K) u J).ker=Module.finrank K B.ker:=by
    calc
      _=Module.finrank K ((kerRestrict (K:=K) u J).ker.map H.subtype):=
        (Submodule.equivMapOfInjective _ H.subtype_injective _).finrank_eq
      _=Module.finrank K ↥(H⊓coordinateSupport (Finset.univ\J)):=by rw [kerRestrict_map_ker_eq]
      _=Module.finrank K (B.ker.map (extendWord (Finset.univ\J))):=by rw [relation_on_supported_complement]
      _=_:=(Submodule.equivMapOfInjective _ (extendWord_injective _) _).finrank_eq.symm
  have hn:=LinearMap.finrank_range_add_finrank_ker (kerRestrict (K:=K) u J)
  rw [he] at hn
  have hb:=LinearMap.finrank_range_add_finrank_ker B
  have hrB:B.range=complementSpan (K:=K) u J:=by
    change (restrictedBankMap (K:=K) u (Finset.univ\J)).range=_
    unfold restrictedBankMap complementSpan
    rw [bankMap_range]
  rw [hrB,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hb
  change Module.finrank K (complementSpan (K:=K) u J)+Module.finrank K B.ker=(Finset.univ\J).card at hb
  have ht:=LinearMap.finrank_range_add_finrank_ker (bankMap (K:=K) u)
  rw [bankMap_range,Module.finrank_fintype_fun_eq_card] at ht
  change Module.finrank K (Submodule.span K (Set.range u))+Module.finrank K H=Fintype.card I at ht
  have hc:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
  rw [Finset.card_univ] at hc
  change Module.finrank K (kerRestrict (K:=K) u J).range+Module.finrank K B.ker=Module.finrank K H at hn
  omega

#print axioms bankMap_extendWord
#print axioms relation_on_supported_complement
#print axioms kerRestrict_map_ker_eq
#print axioms kerRestrict_rank_formula
end M3TwoTriangle
