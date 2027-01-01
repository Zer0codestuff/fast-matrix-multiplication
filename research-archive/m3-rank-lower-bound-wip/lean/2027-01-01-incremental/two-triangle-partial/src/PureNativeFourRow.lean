import PureNativeFourEq

/-! Opposite held-bank version of the exact four-label span, by
physical transpose and cyclic reversal. Only the needed inclusion
is exposed, avoiding a second chart-specific dual computation. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "TTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem pure_native_four_rowspan_le {T:TTape} (h:T.BrentExact) (a r:Vec3 K) (ha:a≠0) (hr:r≠0)
    (o:I) (G:Finset I) (hG:G.card=4) (hactive:activeSlice T (dyad a r)={o}∪G)
    (hU:T.U o∉pointBank (Q:=Fin 3) a) (hV:T.V o∉rowOnlyBank (P:=Fin 3) (K∙r)):
    labelSpan (K:=K) T.V G≤rowOnlyBank (P:=Fin 3) (K∙r)⊔K∙T.V o:=by
  classical
  let S:=T.reverse.rotate
  have hact:activeSlice S (dyad r a)={o}∪G:=by
    change activeSlice T.reverse.rotate (Matrix.vecMulVec r a)=_
    rw [activeSlice_reverse_rotate_outer]
    exact hactive
  have hUne:T.U o≠0:=fun he=>hU (he.symm ▸ Submodule.zero_mem _)
  have hVne:S.V o≠0:=by
    change (T.U o).transpose≠0
    intro he;apply hUne;exact Matrix.transpose_injective (by simpa using he)
  have hdis:Disjoint (rowOnlyBank (P:=Fin 3) (K∙a)) (K∙S.V o):=by
    apply Submodule.disjoint_span_singleton_of_notMem
    intro he;apply hU
    change (T.U o).transpose∈rowOnlyBank _ at he
    intro q
    have hh:=he q
    simpa [Matrix.transpose_transpose] using hh
  have hnot:S.U o∉pointBank (Q:=Fin 3) r:=hV
  have hspan:=pure_native_four_span h.reverse.rotate r a hr ha o G hG hact hVne hdis hnot
  let tr:Mat3 K≃ₗ[K]Mat3 K:=Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K
  have hle:labelSpan (K:=K) T.V G≤(labelSpan (K:=K) S.U G).comap tr.toLinearMap:=by
    apply Submodule.span_le.mpr
    rintro M ⟨j,rfl⟩
    exact Submodule.subset_span ⟨j,rfl⟩
  intro M hm
  have hm':M.transpose∈pointBank (Q:=Fin 3) r⊔K∙S.U o:=by
    rw [hspan];exact hle hm
  obtain ⟨A,hA,B,hB,hAB⟩:=Submodule.mem_sup.mp hm'
  have ha':A.transpose∈rowOnlyBank (P:=Fin 3) (K∙r):=by
    intro q;simpa [Matrix.transpose_transpose] using hA q
  have hb':B.transpose∈K∙T.V o:=by
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hB
    refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
    have he:=congrArg Matrix.transpose hc
    change (c • (T.V o).transpose).transpose=B.transpose at he
    simpa [Matrix.transpose_smul,Matrix.transpose_transpose] using he
  have hEq:A.transpose+B.transpose=M:=by
    have he:=congrArg Matrix.transpose hAB
    simpa [Matrix.transpose_add,Matrix.transpose_transpose] using he
  rw [←hEq]
  exact Submodule.add_mem _ ((le_sup_left : rowOnlyBank (P:=Fin 3) (K∙r)≤_) ha') ((le_sup_right : K∙T.V o≤_) hb')

#print axioms pure_native_four_rowspan_le
end M3TwoTriangle
