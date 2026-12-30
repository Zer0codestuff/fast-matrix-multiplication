import CHigh222Proof09
import TwinMatched

/-! Canonical source body: HighSandwichCells -/

/-! Projectively separated exterior rows and columns isolate each
of four literal label cells. Subtracting known terms only requires
membership in the target subspace, never a normalized projector. -/
open scoped Matrix BigOperators
namespace M3High222
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter M3Twin
variable {K I X:Type*} [Field K] [Fintype I] [DecidableEq I]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem dual_two_dirs (r:Fin 2→(Fin 3 → K)) (hn:∀g,r g≠0)
    (hd:∀g h:Fin 2,g≠h → r g∉K∙(r h)) (g:Fin 2):
    ∃x:(Fin 3 → K),dotProduct (r g) x=1∧∀h:Fin 2,h≠g → dotProduct (r h) x=0:=by
  have hli:LinearIndependent K (![r 0,r 1]:Fin 2→(Fin 3 → K)):=by
    apply linearIndependent_fin2.mpr
    exact ⟨hn 1,fun c hc=>hd 0 1 (by decide) (Submodule.mem_span_singleton.mpr ⟨c,hc⟩)⟩
  obtain ⟨x,y,hx₀,hx₁,hy₀,hy₁⟩:=dual_pair (r 0) (r 1) hli
  fin_cases g
  · refine ⟨x,by rw [dotProduct_comm];exact hx₀,?_⟩
    intro h hne;fin_cases h
    · exact False.elim (hne rfl)
    · rw [dotProduct_comm];exact hx₁
  · refine ⟨y,by rw [dotProduct_comm];exact hy₁,?_⟩
    intro h hne;fin_cases h
    · rw [dotProduct_comm];exact hy₀
    · exact False.elim (hne rfl)

theorem line_dot_nonzero (z r x:(Fin 3 → K)) (hz:z≠0) (hl:z∈K∙r) (hx:dotProduct r x=1):
    dotProduct z x≠0:=by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hl
  have hc0:c≠0:=by intro he;apply hz;rw [←hc,he,zero_smul]
  rw [←hc,smul_dotProduct,hx,smul_eq_mul,mul_one]
  exact hc0

theorem line_dot_zero (z r x:(Fin 3 → K)) (hl:z∈K∙r) (hx:dotProduct r x=0):
    dotProduct z x=0:=by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hl
  rw [←hc,smul_dotProduct,hx,smul_zero]

theorem mem_other_of_union (G:Fin 2 → Finset I) (g:Fin 2) (i:I)
    (hi:i∈G 0∪G 1) (hg:i∉G g):∃h:Fin 2,h≠g∧i∈G h:=by
  fin_cases g
  · exact ⟨1,by decide,(Finset.mem_union.mp hi).resolve_left hg⟩
  · exact ⟨0,by decide,(Finset.mem_union.mp hi).resolve_right hg⟩

theorem isolated_sandwich_cell (G H:Fin 2 → Finset I) (he:G 0∪G 1=H 0∪H 1)
    (u v:I→(Fin 3 → K)) (r s:Fin 2→(Fin 3 → K)) (B:I → X) (L:Submodule K X)
    (hr:∀g,r g≠0) (hs:∀g,s g≠0)
    (hrd:∀g h:Fin 2,g≠h → r g∉K∙(r h)) (hsd:∀g h:Fin 2,g≠h → s g∉K∙(s h))
    (hu:∀g i,i∈G g → u i≠0∧u i∈K∙(r g))
    (hv:∀h i,i∈H h → v i≠0∧v i∈K∙(s h))
    (hNative:∀x y:(Fin 3 → K),(∑ i:I,(dotProduct (u i) x*dotProduct (v i) y) • B i)∈L)
    (hKnown:∀i,i∉G 0∪G 1→∀x y:(Fin 3 → K),(dotProduct (u i) x*dotProduct (v i) y) • B i∈L)
    (g h:Fin 2):∃c:I → K,(∀i∈cell G H g h,c i≠0)∧∑ i∈cell G H g h,c i • B i∈L:=by
  classical
  obtain ⟨x,hx,hx0⟩:=dual_two_dirs r hr hrd g
  obtain ⟨y,hy,hy0⟩:=dual_two_dirs s hs hsd h
  let c:I → K:=fun i=>dotProduct (u i) x*dotProduct (v i) y
  let J:=cell G H g h
  have hc:∀i∈J,c i≠0:=by
    intro i hi
    obtain ⟨hiG,hiH⟩:=Finset.mem_inter.mp hi
    have hUi:=hu g i hiG
    have hVi:=hv h i hiH
    exact mul_ne_zero (line_dot_nonzero _ _ _ hUi.1 hUi.2 hx) (line_dot_nonzero _ _ _ hVi.1 hVi.2 hy)
  have hrest:(∑ i∈Finset.univ\J,c i • B i)∈L:=by
    apply Submodule.sum_mem
    intro i hi
    have hj:i∉J:=(Finset.mem_sdiff.mp hi).2
    by_cases hU:i∈G 0∪G 1
    · have hV:i∈H 0∪H 1:=he ▸ hU
      by_cases hg:i∈G g
      · have hh:i∉H h:=fun hh=>hj (Finset.mem_inter.mpr ⟨hg,hh⟩)
        obtain ⟨t,ht,hi'⟩:=mem_other_of_union H h i hV hh
        have hz:=line_dot_zero _ _ _ (hv t i hi').2 (hy0 t ht)
        simp [c,hz]
      · obtain ⟨t,ht,hi'⟩:=mem_other_of_union G g i hU hg
        have hz:=line_dot_zero _ _ _ (hu t i hi').2 (hx0 t ht)
        simp [c,hz]
    · exact hKnown i hU x y
  have htotal:(∑ i:I,c i • B i)∈L:=hNative x y
  have hsum:∑ i∈J,c i • B i=(∑ i:I,c i • B i)-(∑ i∈Finset.univ\J,c i • B i):=by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact Finset.sum_sdiff (Finset.subset_univ J)
  exact ⟨c,hc,hsum.symm ▸ Submodule.sub_mem _ htotal hrest⟩

#print axioms dual_two_dirs
#print axioms isolated_sandwich_cell
end M3High222
