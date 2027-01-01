import PureNativeSupportSplit

/-! A rank-one test, one active old mixed label, and four other
labels. Exact dual separation plus literal cardinality forces the
entire four-label span to equal the native pointbank plus the old
one-dimensional mixed direction. Reusable in both coloop branches. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "TTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem generic_labelSpan_singleton {X:Type*} [AddCommGroup X] [Module K X]
    (v:I→X) (i:I):labelSpan (K:=K) v {i}=K∙v i:=by
  unfold labelSpan
  congr 1
  ext x;constructor
  · rintro ⟨j,rfl⟩
    have he:j.val=i:=Finset.mem_singleton.mp j.property
    simp [he]
  · intro hx;have he:x=v i:=by simpa using hx
    subst x;exact ⟨⟨i,by simp⟩,rfl⟩

theorem pure_native_four_span {T:TTape} (h:T.BrentExact) (a r:Vec3 K) (ha:a≠0) (hr:r≠0)
    (o:I) (G:Finset I) (hG:G.card=4) (hactive:activeSlice T (dyad a r)={o}∪G)
    (hV:T.V o≠0) (hdis:Disjoint (rowOnlyBank (P:=Fin 3) (K∙r)) (K∙T.V o))
    (hU:T.U o∉pointBank (Q:=Fin 3) a):
    pointBank (Q:=Fin 3) a⊔K∙T.U o=labelSpan (K:=K) T.U G:=by
  classical
  let O:Finset I:={o}
  let S:=labelSpan (K:=K) T.U G
  let A:=pointBank (Q:=Fin 3) a
  let B:=K∙T.U o
  have hO:O⊆activeSlice T (dyad a r):=by rw [hactive];exact Finset.subset_union_left
  have hli:LinearIndependent K (fun j:{j//j∈O}=>T.V j.val):=by
    change LinearIndepOn K T.V (O:Set I)
    simpa [O] using (linearIndepOn_singleton_iff K).mpr hV
  have hdis':Disjoint (rowOnlyBank (P:=Fin 3) (K∙r)) (labelSpan (K:=K) T.V O):=by
    rw [show O={o} from rfl,generic_labelSpan_singleton];exact hdis
  have hle:=pure_native_contains_both h a r hr O G (fun j hj=>hactive ▸ hj) hO hli hdis'
  rw [show O={o} from rfl,generic_labelSpan_singleton] at hle
  change A⊔B≤S at hle
  have hA:Module.finrank K A=3:=by rw [pointBank_finrank a ha,Fintype.card_fin]
  have hlt:A<A⊔B:=by
    apply lt_of_le_of_ne le_sup_left
    intro he
    have hm:T.U o∈A⊔B:=(le_sup_right:B≤A⊔B) (Submodule.subset_span (by simp [B]))
    change T.U o∉A at hU
    exact hU (he.symm ▸ hm)
  have hl:=Submodule.finrank_lt_finrank_of_lt hlt
  have hup:=LinearMap.finrank_range_le (restrictedBankMap (K:=K) T.U G)
  have hRange:(restrictedBankMap (K:=K) T.U G).range=S:=by unfold restrictedBankMap S labelSpan;rw [bankMap_range]
  rw [hRange,Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hG] at hup
  change A⊔B=S
  exact Submodule.eq_of_le_of_finrank_le hle (by change Module.finrank K S≤Module.finrank K ↥(A⊔B);omega)

#print axioms generic_labelSpan_singleton
#print axioms pure_native_four_span
end M3TwoTriangle
