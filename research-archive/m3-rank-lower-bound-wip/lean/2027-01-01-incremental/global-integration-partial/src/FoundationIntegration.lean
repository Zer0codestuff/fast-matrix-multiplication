import AtomCountTransport
import StrongPointcap
import AtomIncidence

/-! Exact integration of the compiled floor21, strong pointcap3 and
sharp plane8 interfaces for arbitrary 3-element physical index types.
No atom-forcing or graph-exclusion theorem is assumed. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Atoms Module
universe uK uP uQ uS uI
variable {K:Type uK} [Field K] {P:Type uP} {Q:Type uQ} {S:Type uS} {I:Type uI}
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

def reindexPhysicalAll (T:MatrixTape K P Q S I)
    {P' Q' S':Type*} (ep:P'≃P) (eq:Q'≃Q) (es:S'≃S) :
    MatrixTape K P' Q' S' I :=
  ⟨fun i p q=>T.U i (ep p) (eq q),
   fun i q s=>T.V i (eq q) (es s),
   fun i s p=>T.W i (es s) (ep p)⟩

theorem reindexPhysicalAll_exact
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    {P' Q' S':Type*} (ep:P'≃P) (eq:Q'≃Q) (es:S'≃S) :
    (reindexPhysicalAll T ep eq es).BrentExact := by
  classical
  intro p q q' s s' p'
  simpa [reindexPhysicalAll,ep.apply_eq_iff_eq,eq.apply_eq_iff_eq,es.apply_eq_iff_eq] using
    hT (ep p) (eq q) (eq q') (es s) (es s') (ep p')

theorem floor21_generic {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3) :
    21≤Fintype.card I := by
  let ep:Fin 3≃P:=(Fintype.equivFinOfCardEq hp).symm
  let eq:Fin 3≃Q:=(Fintype.equivFinOfCardEq hq).symm
  let es:Fin 3≃S:=(Fintype.equivFinOfCardEq hs).symm
  exact (reindexPhysicalAll_exact hT ep eq es).length_ge_twenty_one

theorem exact_length21 {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21) : Fintype.card I=21 :=
  le_antisymm hr (floor21_generic hT hp hq hs)

theorem exact_length21_minimal {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21) : T.IsMinimal := by
  refine ⟨hT,fun n hn T' hT'=>?_⟩
  have hf:21≤Fintype.card (Fin n):=floor21_generic hT' hp hq hs
  rw [Fintype.card_fin] at hf
  omega

theorem strong_pointCapacity {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21) : PointCapacity T := by
  classical
  intro a ha G hG
  let ep:Fin 3≃P:=(Fintype.equivFinOfCardEq hp).symm
  let eq:Fin 3≃Q:=(Fintype.equivFinOfCardEq hq).symm
  let es:Fin 3≃S:=(Fintype.equivFinOfCardEq hs).symm
  let T':=reindexPhysicalAll T ep eq es
  let a':Fin 3→K:=a ∘ ep
  have ha':a'≠0 := by
    intro he
    apply ha
    funext p
    simpa [a'] using congrFun he (ep.symm p)
  have hG':colPoint T' a' G := by
    intro i hi q
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hG i hi (eq q))
    exact ⟨c,fun p=>(congrFun hc (ep p)).symm⟩
  exact strong_point3 (reindexPhysicalAll_exact hT ep eq es) hr a' ha' G hG'

theorem noSupportFour_length21 {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21) : NoSupportFour T :=
  noSupportFour_of_pointCapacity hT hq (strong_pointCapacity hT hp hq hs hr)
    (strong_pointCapacity hT.reverse.rotate hs hq hp hr)

theorem noSupportFour_all_orientations {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21) :
    NoSupportFour T ∧ NoSupportFour T.rotate ∧ NoSupportFour T.rotate.rotate :=
  ⟨noSupportFour_length21 hT hp hq hs hr,
    noSupportFour_length21 hT.rotate hq hs hp hr,
    noSupportFour_length21 hT.rotate.rotate hs hp hq hr⟩

theorem allCounts_le_five [IsAlgClosed K] [Nonempty P] [Nonempty Q] [Nonempty S]
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21)
    (hA:(cAtoms T.rotate).Nonempty) (hB:(cAtoms T.rotate.rotate).Nonempty)
    (hC:(cAtoms T).Nonempty) :
    (cAtoms T).card≤5 ∧ (cAtoms T.rotate).card≤5 ∧ (cAtoms T.rotate.rotate).card≤5 := by
  obtain ⟨A,hA⟩:=hA
  obtain ⟨B,hB⟩:=hB
  obtain ⟨C,hC⟩:=hC
  refine ⟨cAtoms_card_le_five (exact_length21_minimal hT hp hq hs hr) hp hq
    (strong_pointCapacity hT hp hq hs hr) (fun H hH G hG=>M3SharpPlane.sharp_plane8 hT hp hq hs hr H hH G (fun i hi=>hG i hi)) ((mem_cAtoms _ _).mp hA),
    cAtoms_card_le_five (exact_length21_minimal hT.rotate hq hs hp hr) hq hs
    (strong_pointCapacity hT.rotate hq hs hp hr) (fun H hH G hG=>M3SharpPlane.sharp_plane8 hT.rotate hq hs hp hr H hH G (fun i hi=>hG i hi)) ((mem_cAtoms _ _).mp hB),?_⟩
  apply cAtoms_card_le_five (exact_length21_minimal hT.rotate.rotate hs hp hq hr) hs hp
    (strong_pointCapacity hT.rotate.rotate hs hp hq hr) (fun H hH G hG=>M3SharpPlane.sharp_plane8 hT.rotate.rotate hs hp hq hr H hH G (fun i hi=>hG i hi)) (A0:=C)
  change CAtom T C
  exact (mem_cAtoms _ _).mp hC

#print axioms reindexPhysicalAll_exact
#print axioms floor21_generic
#print axioms exact_length21_minimal
#print axioms strong_pointCapacity
#print axioms noSupportFour_all_orientations
#print axioms allCounts_le_five
end M3Integration
