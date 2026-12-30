import FullPointFourCapacity
import NativePartialTranspose
/-! An arbitrary native five-dimensional test space with an outer
aggregate of dimension at most two is an actual rectangular physical
hyperplane after compression. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap M3PlaneFilter
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty Q] [DecidableEq I] [DecidableEq P] [DecidableEq Q] [DecidableEq S]

theorem native_five_colplane14
    {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (G:Finset I) (E:Submodule K (Matrix P S K)) (hE:supported T G E)
    (h5:Module.finrank K E=5) (hc:Module.finrank K (colAggregate E)≤2) :
    14≤G.card := by
  classical
  let H:=colAggregate E
  have hEH:E≤columnBank H:=fun C hC s=>Submodule.subset_span ⟨C,hC,s,rfl⟩
  have hd:=Submodule.finrank_mono hEH
  rw [columnBank_finrank,hs,h5] at hd
  have hH2 : Module.finrank K H=2 := by change Module.finrank K H≤2 at hc; omega
  have hHn : H≠⊥ := by intro he; rw [he,finrank_bot] at hH2; omega
  obtain ⟨b,hb,hb0⟩:=(Submodule.ne_bot_iff _).mp hHn
  obtain ⟨a,ha,hli,hspan⟩:=pair_basis_of_nonzero H hH2 b hb hb0
  obtain ⟨ap,bp,h1,h2,h3,h4⟩:=dual_pair a b hli
  let t:Fin 2→P→K:=![a,b]
  let s:Fin 2→P→K:=![ap,bp]
  have hdual : ∀ i j,dotProduct (s i) (t j)=if i=j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [s,t,h1,h2,h3,h4]
  have hspan' : H=Submodule.span K ({t 0,t 1}:Set (P→K)) := by simpa [t] using hspan
  have hh:=plane_hyperplane14_after_projection (T:=T.rotate) h.rotate hq hs H t s hspan' hdual E h5 hEH
    G ∅ hE (matrixChart s) (matrixChart_outer s t hdual) (by simp)
  simpa using hh

theorem native_five_rowplane14
    {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (G:Finset I) (E:Submodule K (Matrix P S K)) (hE:supported T G E)
    (h5:Module.finrank K E=5) (hr:Module.finrank K (rowAggregate E)≤2) :
    14≤G.card := by
  let tr := (Matrix.transposeLinearEquiv P S K K).toLinearMap
  let E':=E.map tr
  have hE5 : Module.finrank K E'=5 := by
    rw [← (Submodule.equivMapOfInjective tr (Matrix.transposeLinearEquiv P S K K).injective E).finrank_eq,h5]
  exact native_five_colplane14 h.reverse.rotate hs hq hp G E' (supported_partial_transpose hE) hE5 hr

#print axioms native_five_colplane14
#print axioms native_five_rowplane14
end M3Native
