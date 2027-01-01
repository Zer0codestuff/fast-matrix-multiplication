import SharpPlane
import AtomExtensions
import AtomGeometry

/-! Integration of the verified sharp plane capacity with the atom
interface, and exact cyclic/reflection transport of maximality.
No lower bound on the number of atoms is asserted here. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Atoms
universe u
variable {K:Type u} [Field K] {P Q S I:Type*}
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem sharp_planeCapacity [IsAlgClosed K] [Nonempty P] [Nonempty Q] [Nonempty S]
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21) : PlaneCapacity T :=
  fun H hH G hG=>M3SharpPlane.sharp_plane8 hT hp hq hs hr H hH G (fun i hi=>hG i hi)

theorem rotate_three (T:MatrixTape K P Q S I) : T.rotate.rotate.rotate=T := by
  cases T
  rfl

theorem reverse_twice (T:MatrixTape K P Q S I) : T.reverse.reverse=T := by
  cases T
  rfl

theorem reverse_rotate_twice (T:MatrixTape K P Q S I) :
    T.reverse.rotate.reverse.rotate=T := by
  cases T
  rfl

theorem rotate_reverse_rotate (T:MatrixTape K P Q S I) :
    T.rotate.reverse.rotate=T.reverse := rfl

theorem rotate_rotate_reverse_rotate (T:MatrixTape K P Q S I) :
    T.rotate.rotate.reverse.rotate=T.reverse.rotate.rotate := rfl

theorem CAtom_reverse_rotate_iff (T:MatrixTape K P Q S I) (G:Finset I) :
    CAtom T.reverse.rotate G ↔ CAtom T G := by
  have hf (T₀:MatrixTape K P Q S I) (h:CAtom T₀ G) : CAtom T₀.reverse.rotate G := by
    obtain ⟨h3,a,r,ha,hr,hG⟩:=h
    exact ⟨h3,r,a,hr,ha,(activeSlice_reverse_rotate_outer T₀ a r).trans hG⟩
  constructor
  · rintro ⟨h3,r,a,hr,ha,hG⟩
    exact ⟨h3,a,r,ha,hr,(activeSlice_reverse_rotate_outer T a r).symm.trans hG⟩
  · exact hf T

theorem cAtoms_reverse_rotate (T:MatrixTape K P Q S I) :
    cAtoms T.reverse.rotate=cAtoms T := by
  ext G
  simp [CAtom_reverse_rotate_iff]

theorem cAtoms_reverse (T:MatrixTape K P Q S I) :
    cAtoms T.reverse=cAtoms T.rotate := by
  rw [←rotate_reverse_rotate,cAtoms_reverse_rotate]

theorem cAtoms_reverse_rotate_rotate (T:MatrixTape K P Q S I) :
    cAtoms T.reverse.rotate.rotate=cAtoms T.rotate.rotate := by
  rw [←rotate_rotate_reverse_rotate,cAtoms_reverse_rotate]

theorem atomCount_rotate (T:MatrixTape K P Q S I) : atomCount T.rotate=atomCount T := by
  unfold atomCount
  rw [rotate_three]
  omega

theorem atomCount_reverse (T:MatrixTape K P Q S I) : atomCount T.reverse=atomCount T := by
  unfold atomCount
  rw [cAtoms_reverse,cAtoms_reverse_rotate,cAtoms_reverse_rotate_rotate]
  omega

theorem extensionMaximal_rotate (T:MatrixTape K P Q S I) (h:ExtensionAtomMaximal T) :
    ExtensionAtomMaximal T.rotate := by
  refine ⟨h.1.rotate,?_⟩
  intro L instL f T' hT'
  have hh := h.2 L f T'.rotate.rotate hT'.rotate.rotate
  rw [atomCount_rotate,atomCount_rotate] at hh
  rwa [atomCount_rotate]

theorem extensionMaximal_reverse (T:MatrixTape K P Q S I) (h:ExtensionAtomMaximal T) :
    ExtensionAtomMaximal T.reverse := by
  refine ⟨h.1.reverse,?_⟩
  intro L instL f T' hT'
  have hh := h.2 L f T'.reverse hT'.reverse
  rw [atomCount_reverse] at hh
  rwa [atomCount_reverse]

/-- The six cyclic/reflected orientations realize all permutations of
the three support-family counts. -/
theorem count_order_six (T:MatrixTape K P Q S I) :
    ((cAtoms T).card≤(cAtoms T.rotate).card ∧ (cAtoms T.rotate).card≤(cAtoms T.rotate.rotate).card) ∨
    ((cAtoms T.rotate).card≤(cAtoms T.rotate.rotate).card ∧ (cAtoms T.rotate.rotate).card≤(cAtoms T).card) ∨
    ((cAtoms T.rotate.rotate).card≤(cAtoms T).card ∧ (cAtoms T).card≤(cAtoms T.rotate).card) ∨
    ((cAtoms T.reverse).card≤(cAtoms T.reverse.rotate).card ∧
      (cAtoms T.reverse.rotate).card≤(cAtoms T.reverse.rotate.rotate).card) ∨
    ((cAtoms T.reverse.rotate).card≤(cAtoms T.reverse.rotate.rotate).card ∧
      (cAtoms T.reverse.rotate.rotate).card≤(cAtoms T.reverse).card) ∨
    ((cAtoms T.reverse.rotate.rotate).card≤(cAtoms T.reverse).card ∧
      (cAtoms T.reverse).card≤(cAtoms T.reverse.rotate).card) := by
  rw [cAtoms_reverse,cAtoms_reverse_rotate,cAtoms_reverse_rotate_rotate]
  omega

#print axioms sharp_planeCapacity
#print axioms CAtom_reverse_rotate_iff
#print axioms cAtoms_reverse_rotate
#print axioms cAtoms_reverse
#print axioms cAtoms_reverse_rotate_rotate
#print axioms atomCount_rotate
#print axioms atomCount_reverse
#print axioms extensionMaximal_rotate
#print axioms extensionMaximal_reverse
#print axioms count_order_six
end M3Integration
