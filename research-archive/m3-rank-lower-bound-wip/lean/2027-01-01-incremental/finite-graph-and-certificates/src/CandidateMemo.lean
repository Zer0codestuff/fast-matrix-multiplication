import CandidateAtoms
import MemoSignal
namespace M3Graph

def fetchValue [DecidableEq ι] (L : List (ι × α)) (f : ι→α) (i : ι) : α :=
  match L with
  | [] => f i
  | (j,x)::xs => if i=j then x else fetchValue xs f i

theorem fetchValue_map [DecidableEq ι] (L : List ι) (f : ι→α) (i : ι) :
    fetchValue (L.map fun j=>(j,f j)) f i=f i := by
  induction L with
  | nil => rfl
  | cons j js ih =>
    change (if i=j then f j else fetchValue (js.map fun j=>(j,f j)) f i)=f i
    split
    · rename_i h; rw [h]
    · exact ih

def edgeMemo (s : Counts) (ks : List Nat) : List (Nat × Nat) :=
    (List.range (bits s)).map fun j=>(j,candidateInput ks j)
def memoEdgeVal (s : Counts) (ks : List Nat) (E : List (Nat × Nat)) : EdgeVal Nat :=
  edgeVal (Ops.packed ks.length) s (fetchValue E (candidateInput ks))

theorem memoEdgeVal_exact (s : Counts) (ks : List Nat) :
    memoEdgeVal s ks (edgeMemo s ks)=edgeVal (Ops.packed ks.length) s (candidateInput ks) := by
  unfold memoEdgeVal edgeMemo
  congr 1
  funext i
  exact fetchValue_map _ _ _

def liveMemo (s : Counts) (ks : List Nat) (E : List (Nat × Nat)) : List (Slot × Nat) :=
  (slots s).map fun x=>(x,Signal.live (Ops.packed ks.length) s (memoEdgeVal s ks E) x)

def candidateAtomWordMemo (s : Counts) (ks : List Nat)
    (E : List (Nat × Nat)) (L : List (Slot × Nat)) (a : Atom) : Nat :=
  let o := Ops.packed ks.length
  let e := memoEdgeVal s ks E
  MemoSignal.value o s e (fetchValue L (Signal.live o s e)) a

theorem candidateAtomWordMemo_exact (s : Counts) (ks : List Nat)
    (E : List (Nat × Nat)) (L : List (Slot × Nat))
    (hE : edgeMemo s ks=E) (hL : liveMemo s ks E=L) (a : Atom) :
    candidateAtomWord s ks a=candidateAtomWordMemo s ks E L a := by
  rw [←hL,←hE]
  unfold candidateAtomWordMemo liveMemo
  have he := memoEdgeVal_exact s ks
  rw [he]
  have hl : fetchValue ((slots s).map fun x => (x,Signal.live (Ops.packed ks.length) s
      (edgeVal (Ops.packed ks.length) s (candidateInput ks)) x))
      (Signal.live (Ops.packed ks.length) s (edgeVal (Ops.packed ks.length) s (candidateInput ks)))=
      Signal.live (Ops.packed ks.length) s (edgeVal (Ops.packed ks.length) s (candidateInput ks)) := by
    funext x
    exact fetchValue_map _ _ _
  dsimp only
  rw [hl,MemoSignal.value_eq]
  rfl

end M3Graph
