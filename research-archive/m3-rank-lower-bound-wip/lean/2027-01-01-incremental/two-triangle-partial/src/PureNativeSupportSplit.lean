import PureNativeRowFactor

/-! A rank-one slice has old mixed labels with a held V span
disjoint from its native rowpoint. The remaining pure U span
contains BOTH the native pointbank and all mixed U directions.
The proof is by dual separation, using only exact literal
independence of the old V factors. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "TTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

 theorem native_pure_dual_identity {T:TTape} (h:T.BrentExact) (a r:Vec3 K)
    (O P:Finset I) (hs:activeSlice T (dyad a r)⊆O∪P)
    (f:Mat3 K→ₗ[K]K) (hf:labelSpan (K:=K) T.U P≤f.ker):
    nativeRowFactor a r f=∑ i∈O,(T.gamma (dyad a r) i*f (T.U i)) • T.V i:=by
  classical
  apply tracePair_right_separates
  intro B
  rw [←nativeRowFactor_pairing,←h.mul_cycleCB (dyad a r) B,map_sum]
  have hzero (i:I) (hi:i∉O):f ((T.beta B i*T.gamma (dyad a r) i) • T.U i)=0:=by
    rw [map_smul]
    by_cases hp:i∈P
    · have he:f (T.U i)=0:=LinearMap.mem_ker.mp (hf (Submodule.subset_span ⟨⟨i,hp⟩,rfl⟩))
      rw [he,smul_zero]
    · have hnot:i∉activeSlice T (dyad a r):=fun hm=>by
        have hmem:=Finset.mem_union.mp (hs hm)
        exact hmem.elim hi hp
      have hz:T.gamma (dyad a r) i=0:=by simpa [activeSlice] using hnot
      simp [hz]
  calc
    _=∑ i∈O,f ((T.beta B i*T.gamma (dyad a r) i) • T.U i):=by
      symm;exact Finset.sum_subset (Finset.subset_univ O) (fun i _ hi=>hzero i hi)
    _=_:=by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul,map_smul]
      change _= (T.gamma (dyad a r) i*f (T.U i))*T.beta B i
      simp [smul_eq_mul,mul_assoc,mul_comm,mul_left_comm]

theorem pure_native_contains_both {T:TTape} (h:T.BrentExact) (a r:Vec3 K) (hr:r≠0)
    (O P:Finset I) (hs:activeSlice T (dyad a r)⊆O∪P)
    (hO:O⊆activeSlice T (dyad a r))
    (hV:LinearIndependent K (fun i:{i//i∈O}=>T.V i.val))
    (hdis:Disjoint (rowOnlyBank (P:=Fin 3) (K∙r)) (labelSpan (K:=K) T.V O)):
    pointBank (Q:=Fin 3) a⊔labelSpan (K:=K) T.U O≤labelSpan (K:=K) T.U P:=by
  classical
  let S:=labelSpan (K:=K) T.U P
  have hfzero (f:Mat3 K→ₗ[K]K) (hf:S≤f.ker):
      (∀q:Fin 3,f (dyad a (basisE q))=0)∧∀i∈O,f (T.U i)=0:=by
    have he:=native_pure_dual_identity h a r O P hs f hf
    have hn:nativeRowFactor a r f∈rowOnlyBank (P:=Fin 3) (K∙r):=nativeRowFactor_mem a r f
    have ho:nativeRowFactor a r f∈labelSpan (K:=K) T.V O:=by
      rw [he]
      exact Submodule.sum_mem _ (fun i hi=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩))
    have hz:nativeRowFactor a r f=0:=by
      have hm:nativeRowFactor a r f∈rowOnlyBank (P:=Fin 3) (K∙r)⊓labelSpan (K:=K) T.V O:=⟨hn,ho⟩
      rw [disjoint_iff.mp hdis] at hm
      simpa using hm
    constructor
    · intro q
      obtain ⟨s,hs0⟩:=Function.ne_iff.mp hr
      have hh:=congrFun (congrFun hz q) s
      change f (dyad a (basisE q))*r s=0 at hh
      exact (mul_eq_zero.mp hh).resolve_right hs0
    · intro i hi
      have hsum:(∑ j: {j//j∈O},(T.gamma (dyad a r) j.val*f (T.U j.val)) • T.V j.val)=0:=by
        rw [←Finset.sum_subtype O (fun _=>Iff.rfl) (fun j:I=>(T.gamma (dyad a r) j*f (T.U j)) • T.V j)]
        exact he.symm.trans hz
      have hcoeff:=Fintype.linearIndependent_iff.mp hV (fun j=>T.gamma (dyad a r) j.val*f (T.U j.val)) hsum
      have hgamma:T.gamma (dyad a r) i≠0:=(Finset.mem_filter.mp (hO hi)).2
      exact (mul_eq_zero.mp (hcoeff ⟨i,hi⟩)).resolve_left hgamma
  apply sup_le
  · rw [pointBank_span_dyads]
    apply Submodule.span_le.mpr
    rintro M ⟨q,rfl⟩
    by_contra hn
    obtain ⟨f,hne,hf⟩:=Submodule.exists_le_ker_of_notMem hn
    exact hne ((hfzero f hf).1 q)
  · apply Submodule.span_le.mpr
    rintro M ⟨i,rfl⟩
    by_contra hn
    obtain ⟨f,hne,hf⟩:=Submodule.exists_le_ker_of_notMem hn
    exact hne ((hfzero f hf).2 i.val i.property)

#print axioms native_pure_dual_identity
#print axioms pure_native_contains_both
end M3TwoTriangle
