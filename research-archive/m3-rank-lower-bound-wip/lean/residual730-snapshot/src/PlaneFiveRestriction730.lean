import PlaneSixCode730
/-! Restriction and zero-padding of literal relation codes;
coordinates discarded here are precisely the old reciprocal triple. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3SharpPlane
variable {K:Type*} [Field K]

noncomputable def pad730 (J G:Finset (Fin 21)) :
    ({i // i∈G}→K)→ₗ[K]({i // i∈J}→K):=by
  classical
  exact {
    toFun := fun v i=>if hi:i.val∈G then v ⟨i.val,hi⟩ else 0
    map_add' := by intro v w;funext i;by_cases hi:i.val∈G <;> simp [hi]
    map_smul' := by intro c v;funext i;by_cases hi:i.val∈G <;> simp [hi] }

theorem pad730_restrict (J G:Finset (Fin 21)) (hG:G⊆J) (v:{i // i∈G}→K):
    restrictWord J G hG (pad730 J G v)=v:=by
  classical
  funext i
  simp [restrictWord,pad730,i.property]

theorem pad730_bank (T:Tape730 (K:=K)) (J G:Finset (Fin 21)) (hG:G⊆J)
    (v:{i // i∈G}→K):
    (∑i:{i // i∈J},pad730 J G v i•T.U i.val)=∑i:{i // i∈G},v i•T.U i.val:=by
  classical
  let f:Fin 21→Mat3 (K:=K):=fun i=>if hi:i∈G then v ⟨i,hi⟩•T.U i else 0
  have hJ':(∑i:{i // i∈J},pad730 J G v i•T.U i.val)=∑i:{i // i∈J},f i.val:=by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hmem:i.val∈G <;>simp [pad730,f,hmem]
  have hG':(∑i:{i // i∈G},v i•T.U i.val)=∑i:{i // i∈G},f i.val:=by
    apply Finset.sum_congr rfl
    intro i hi
    simp [f,i.property]
  rw [hJ',hG',←Finset.sum_subtype J (fun _=>Iff.rfl),←Finset.sum_subtype G (fun _=>Iff.rfl)]
  exact (Finset.sum_subset hG (fun i hi hn=>by simp [f,hn])).symm

theorem restrict_injective_on_zero730 (J G:Finset (Fin 21)) (hG:G⊆J)
    (E:Submodule K ({i // i∈J}→K))
    (hzero:∀v∈E,∀i:{i // i∈J},i.val∉G→v i=0):
    Function.Injective ((restrictWord J G hG).domRestrict E):=by
  intro u v he
  apply Subtype.ext
  funext i
  by_cases hi:i.val∈G
  · exact congrFun he ⟨i.val,hi⟩
  · rw [hzero u.val u.property i hi,hzero v.val v.property i hi]

theorem restrict_zero_rank730 (J G:Finset (Fin 21)) (hG:G⊆J)
    (E:Submodule K ({i // i∈J}→K))
    (hzero:∀v∈E,∀i:{i // i∈J},i.val∉G→v i=0):
    Module.finrank K (E.map (restrictWord J G hG))=Module.finrank K E:=by
  let f: E→ₗ[K]({i // i∈G}→K):=(restrictWord J G hG).domRestrict E
  have he:f.range=E.map (restrictWord J G hG):=by
    ext v
    constructor
    · rintro ⟨u,rfl⟩;exact ⟨u.val,u.property,rfl⟩
    · rintro ⟨u,hu,rfl⟩;exact ⟨⟨u,hu⟩,rfl⟩
  rw [←he]
  exact (LinearEquiv.ofInjective f (restrict_injective_on_zero730 J G hG E hzero)).finrank_eq.symm

theorem restrict_relation_zero730 (T:Tape730 (K:=K)) (J G:Finset (Fin 21)) (hG:G⊆J)
    (E:Submodule K ({i // i∈J}→K))
    (hE:∀v,v∈E↔v∈exteriorRelations T J∧∀i:{i // i∈J},i.val∉G→v i=0):
    E.map (restrictWord J G hG)=exteriorRelations T G:=by
  classical
  ext v
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hrel,hzero⟩:=(hE z).mp hz
    have he:pad730 J G (restrictWord J G hG z)=z:=by
      funext i
      by_cases hi:i.val∈G
      · simp [pad730,restrictWord,hi]
      · simp [pad730,hi,hzero i hi]
    apply LinearMap.mem_ker.mpr
    change (∑i:{i // i∈G},restrictWord J G hG z i•T.U i.val)=0
    rw [←pad730_bank T J G hG,he]
    exact LinearMap.mem_ker.mp hrel
  · intro hv
    refine ⟨pad730 J G v,(hE _).mpr ⟨?_,?_⟩,pad730_restrict J G hG v⟩
    · apply LinearMap.mem_ker.mpr
      change (∑i:{i // i∈J},pad730 J G v i•T.U i.val)=0
      rw [pad730_bank T J G hG]
      exact LinearMap.mem_ker.mp hv
    · intro i hi;simp [pad730,hi]

theorem restrict_probe_code730 (T:Tape730 (K:=K)) (r a:(Fin 3→K)) (J G:Finset (Fin 21)) (hG:G⊆J):
    (probeCode T r J a).map (restrictWord J G hG)=probeCode T r G a:=by
  ext w
  constructor
  · rintro ⟨v,⟨z,⟨B,rfl⟩,rfl⟩,rfl⟩
    exact ⟨exteriorBeta T r G B,⟨B,rfl⟩,rfl⟩
  · rintro ⟨z,⟨B,rfl⟩,rfl⟩
    exact ⟨weightMap (fun j:{i // i∈J}=>T.gamma (Matrix.vecMulVec a r) j) (exteriorBeta T r J B),
      ⟨exteriorBeta T r J B,⟨B,rfl⟩,rfl⟩,rfl⟩

#print axioms pad730_restrict
#print axioms pad730_bank
#print axioms restrict_zero_rank730
#print axioms restrict_relation_zero730
#print axioms restrict_probe_code730
end M3Low223
