import AtomExtensions

/-! An extension-maximal tape has exactly the same atom counts
after every further scalar extension. Monotonicity holds in each
orientation and the sum cannot increase by extremality. -/
noncomputable section
namespace M3Integration
open Classical M3Foundation M3Atoms
universe u
variable {K L:Type u} [Field K] [Field L] {I:Type*} [Fintype I] [DecidableEq I]

theorem extension_maximal_cAtoms_map_eq
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:ExtensionAtomMaximal T) (e:K→+*L):
    cAtoms (T.map e)=cAtoms T:=by
  have hc:=cAtoms_map_card_mono e T
  have ha:=cAtoms_map_card_mono e T.rotate
  have hb:=cAtoms_map_card_mono e T.rotate.rotate
  change (cAtoms T.rotate).card≤(cAtoms (T.map e).rotate).card at ha
  change (cAtoms T.rotate.rotate).card≤(cAtoms (T.map e).rotate.rotate).card at hb
  have hTotal:=h.2 L e (T.map e) (h.1.map e)
  unfold atomCount at hTotal
  have hC:(cAtoms (T.map e)).card=(cAtoms T).card:=by omega
  symm
  apply Finset.eq_of_subset_of_card_le _ (by omega)
  intro G hG
  exact (mem_cAtoms _ _).mpr (atom_map e T G ((mem_cAtoms _ _).mp hG))

set_option pp.fullNames true
#print axioms extension_maximal_cAtoms_map_eq
end M3Integration
