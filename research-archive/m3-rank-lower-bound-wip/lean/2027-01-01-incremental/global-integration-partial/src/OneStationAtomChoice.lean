import RescaleAtomGeneric

/-! Exact unique actual station selection after normalization,
independent of the dependent conductor chart. -/
noncomputable section
open Classical
namespace M3Integration
open M3Foundation M3Atoms M3Native
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem normalized_unique_atom
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (hAtoms:(cAtoms T).card≤1) (hSome:∃ G:Finset I,CAtom T G)
    (c:I→K) (hc:∀ i,c i≠0):
    ∃ (a r:Fin 3→K) (j0:I),a≠0∧r≠0∧
      (activeSlice (T.rescaleU c) (Matrix.vecMulVec a r)).card=3∧
      j0∈activeSlice (T.rescaleU c) (Matrix.vecMulVec a r)∧
      ∀ H:Finset I,CAtom (T.rescaleU c) H→H=activeSlice (T.rescaleU c) (Matrix.vecMulVec a r) := by
  obtain ⟨G,hG⟩:=hSome
  have hmG:G∈cAtoms T:=(mem_cAtoms T G).mpr hG
  have hmG':G∈cAtoms (T.rescaleU c):=by
    rw [(rescaleU_cAtoms T c hc).1]
    exact hmG
  obtain ⟨h3,a,r,ha,hr,hEq⟩:=(mem_cAtoms (T.rescaleU c) G).mp hmG'
  obtain ⟨j0,hj0⟩:=Finset.card_pos.mp (by omega:0<G.card)
  refine ⟨a,r,j0,ha,hr,?_,?_,?_⟩
  · rwa [hEq]
  · rwa [hEq]
  · intro H hH
    have hh:H∈cAtoms (T.rescaleU c):=(mem_cAtoms (T.rescaleU c) H).mpr hH
    have hcard:(cAtoms (T.rescaleU c)).card≤1:=by rw [(rescaleU_cAtoms T c hc).1];exact hAtoms
    rw [hEq]
    exact (Finset.card_le_one.mp hcard) H hh G hmG'

set_option pp.fullNames true
#print axioms normalized_unique_atom
end M3Integration
