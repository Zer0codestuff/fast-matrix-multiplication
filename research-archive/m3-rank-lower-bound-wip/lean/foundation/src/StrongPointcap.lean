import StrongPointcapCoordinate
import Floor21Bridge
/-! All-field universal strong physical point-capacity three, conditional
on no extra unproved rank premise: the pinned licensed floor-21 theorem
is explicitly imported to establish minimality after scalar/coordinate
extension. No claim beyond this foundational theorem. -/
namespace M3Native
open M3Foundation M3Pointcap
variable {K I : Type*} [Field K] [Fintype I]

theorem strong_point3_algclosed [IsAlgClosed K]
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h : T.BrentExact)
    (hr : Fintype.card I=21) (a : Fin 3→K) (ha : a≠0)
    (G : Finset I) (hG : colPoint T a G) : G.card≤3 := by
  classical
  obtain ⟨p₀,hp₀⟩ := exists_nonzero_coord ha
  obtain ⟨T',hT',hG'⟩ := pointChart h a p₀ hp₀ G hG
  have hcard := optionPoint_card p₀
  have h2 : Fintype.card {p : Fin 3 // p≠p₀}=2 := by
    change Fintype.card {p : Fin 3 // p≠p₀}+1=3 at hcard
    omega
  let e : Fin 2≃{p : Fin 3 // p≠p₀} := (Fintype.equivFinOfCardEq h2).symm
  let T'' := T'.reindexPhysicalP (Equiv.optionCongr e)
  have hT'' : T''.BrentExact := hT'.reindexPhysicalP _
  have hmin : T''.IsMinimal := by
    refine ⟨hT'',?_⟩
    intro n hn A hA
    let ef : Fin 3≃Option (Fin 2) := (Fintype.equivFinOfCardEq (show Fintype.card (Option (Fin 2))=3 by decide)).symm
    have hl := (hA.reindexPhysicalP ef).length_ge_twenty_one
    rw [Fintype.card_fin] at hl
    omega
  have hcap := strong_point3_coordinate_minimal hmin (by decide) (by decide) hr
  apply le_trans _ hcap
  apply Finset.card_le_card
  intro i hi
  apply (MatrixTape.mem_kernelLabels T'' dropRowLin i).mpr
  ext p q
  exact hG' i hi (e p) q

/-- Literal physical column-line capacity in every exact length ≤21
ordinary 3×3 matrix multiplication tape, over every field. -/
theorem strong_point3
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h : T.BrentExact)
    (hr : Fintype.card I≤21) (a : Fin 3→K) (ha : a≠0)
    (G : Finset I) (hG : colPoint T a G) : G.card≤3 := by
  classical
  let f := algebraMap K (AlgebraicClosure K)
  have hfloor := h.length_ge_twenty_one
  have hc : Fintype.card I=21 := by omega
  have han : (fun p=>f (a p))≠0 := by
    intro hz; apply ha; funext p
    exact f.injective (by simpa using congrFun hz p)
  apply strong_point3_algclosed (h.map f) hc (fun p=>f (a p)) han G
  intro i hi q
  obtain ⟨c,hc⟩ := hG i hi q
  exact ⟨f c,fun p=>by simpa [MatrixTape.map,map_mul] using congrArg f (hc p)⟩

#print axioms strong_point3_algclosed
#print axioms strong_point3
end M3Native
