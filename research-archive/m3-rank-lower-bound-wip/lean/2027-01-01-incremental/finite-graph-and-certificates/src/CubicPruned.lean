import CandidateAtoms
import PrimitiveSort
namespace M3Graph

/-- We deliberately permit all repeated incidence rows in the cubic profile.
The only local restrictions are no more than two missing axes per row/column,
literal station capacity and triangle uniqueness. In particular, all-one
rows may be repeated three times. -/
def rows3OK (L : List Nat) : Bool :=
  (List.range 3).all (fun j => decide ((L.filter (fun m => !(m.testBit j))).length≤2))
def hitRows3 : List (List Nat) := (sortedRows (hitMasks 3) 3 0).filter rows3OK

theorem hitRows3_complete (L : List Nat) (hl : L.length=3)
    (hm : ∀ x∈L, x∈hitMasks 3) (hs : L.Pairwise (·≤·))
    (hc : rows3OK L=true) : L∈hitRows3 :=
  List.mem_filter.mpr ⟨mem_sortedRows _ _ _ _ hl hm hs (fun x _=>Nat.zero_le x),hc⟩

def canonRows3 : List (List Nat) :=
  hitRows3.filter fun A => (perms 3).all fun p =>
    decide (rowsKey 3 A≤rowsKey 3 (permRows p A))

theorem canonRows3_eq_fast : canonRows3 =
  hitRows3.filter (fun A => (perms 3).all fun p =>
    decide (rowsKey 3 A ≤ rowsKey 3 (permRowsFast p A))) := by
  unfold canonRows3
  simp only [permRows_eq_fast]

def cubicAtA (A : List Nat) : List Graph :=
  (hitRows3.flatMap fun B =>
    (rowMaskLists 3 A B).map (fun M => highGraph A B 3 (rowEdgeMask M B.length))).filter
      (fun g=>degreesOK ns333 g && (g.labels ns333).isSome)

def cubicCanonical : List Graph := canonRows3.flatMap cubicAtA

theorem cubicPruned_complete (A B M : List Nat)
    (hA:A∈canonRows3) (hB:B∈hitRows3) (hm:M∈rowMaskLists 3 A B)
    (hf:degreesOK ns333 (highGraph A B 3 (rowEdgeMask M B.length))=true)
    (hg:((highGraph A B 3 (rowEdgeMask M B.length)).labels ns333).isSome=true) :
    highGraph A B 3 (rowEdgeMask M B.length)∈cubicCanonical := by
  apply List.mem_flatMap.mpr
  refine ⟨A,hA,?_⟩
  apply List.mem_filter.mpr
  exact ⟨List.mem_flatMap.mpr ⟨B,hB,List.mem_map.mpr ⟨M,hm,rfl⟩⟩, by simp [hf,hg]⟩

/-- Exact bitwise cover with a small explicit surviving key list. -/
theorem candidate_atoms_cover_kept (s : Counts) (ks R : List Nat) (p : ProfileKind)
    (W : List (CandidateAtomWitness s ks p))
    (hc : andMasks ks.length (W.map CandidateAtomWitness.value) &&&
      keepWord ks (fun k=>!(R.contains k))=0)
    (k : Nat) (hk:k∈ks) (ha:Atom.Holds s (edgeVal Ops.bool s k.testBit) p) :
    k∈R := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hk
  have hw : (andMasks ks.length (W.map CandidateAtomWitness.value)).testBit i=true := by
    rw [andMasks_bit _ _ i hi]
    apply List.all_eq_true.mpr
    intro v hv
    rcases List.mem_map.mp hv with ⟨w,hw,hv⟩
    rw [←hv,←w.exactWord,candidateAtomWord_bit s ks i hi w.atom,he]
    exact Atom.necessary ha w.atom w.valid
  have hh := congrArg (fun n : Nat => n.testBit i) hc
  simpa [hw,keepWord_bit ks _ i hi,he] using hh

theorem cubic_candidate_atoms_cover (A : List Nat) (ks R : List Nat)
    (he:(cubicAtA A).map (Graph.key ns333)=ks)
    (W:List (CandidateAtomWitness ns333 ks .cubic))
    (hc:andMasks ks.length (W.map CandidateAtomWitness.value) &&&
      keepWord ks (fun k=>!(R.contains k))=0)
    (g:Graph) (hg:g∈cubicAtA A) (ha:key333 ns333 (g.key ns333)=true) :
    g.key ns333∈R := by
  have hk:g.key ns333∈ks := by rw [←he]; exact List.mem_map.mpr ⟨g,hg,rfl⟩
  exact candidate_atoms_cover_kept ns333 ks R .cubic W hc _ hk (Atom.Holds.cubic ns333 _ ha)

end M3Graph
