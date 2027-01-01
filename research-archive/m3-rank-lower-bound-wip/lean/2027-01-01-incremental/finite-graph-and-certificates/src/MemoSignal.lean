import Atoms
namespace M3Graph
namespace MemoSignal
open Signal
variable {α : Type}
def shape (o : Ops α) (s : Counts) (e : EdgeVal α) (lv : Slot → α) : α :=
  o.and (o.all orient fun ab =>
    o.all (pairs (vertices s ab.1) (vertices s ab.2)) fun ij =>
      o.le 1 (Signal.triOver s ab.1 ij.1 ab.2 ij.2) (Signal.tri o e))
    (o.and (o.all axes fun a =>
      o.all (vertices s a) fun i =>
        o.le 3 (Signal.stationBase s a i) (Signal.baseLive o s e))
      (o.le 21 (slots s) (lv)))

def inPlane (o : Ops α) (s : Counts) (e : EdgeVal α) (lv : Slot → α) (a c j : Nat) (x : Slot) : α :=
  let b := 3-a-c
  let l := x.1
  o.and (lv x)
    (o.or (if has s b l then Signal.miss o e b (labAt l b) c j else o.ff)
          (if has s a l && labAt l c != j then e a (labAt l a) c j else o.ff))
def ownX (o : Ops α) (s : Counts) (e : EdgeVal α) (lv : Slot → α) (a c j : Nat) (x : Slot) : α :=
  if labAt x.1 c == j && !(has s a x.1) then lv x else o.ff
def ownZ (o : Ops α) (s : Counts) (e : EdgeVal α) (lv : Slot → α) (a c j : Nat) (x : Slot) : α :=
  if labAt x.1 c == j && has s a x.1 then lv x else o.ff
def planeB (o : Ops α) (s : Counts) (e : EdgeVal α) (lv : Slot → α) (a c j : Nat) (x : Slot) : α :=
  o.and (inPlane o s e lv a c j x) (Signal.bmiss o s e a c j x)
def extra (o : Ops α) (s : Counts) (e : EdgeVal α) (lv : Slot → α) (a c j : Nat) (x : Slot) : α :=
  o.and (inPlane o s e lv a c j x) (o.neg (Signal.bmiss o s e a c j x))
def need (o : Ops α) (s : Counts) (e : EdgeVal α) (lv : Slot → α) (a c j : Nat) (x : Slot) : α :=
  if labAt x.1 c == j then o.ff else
    o.and (lv x) (o.and (o.neg (inPlane o s e lv a c j x))
      (o.or (o.lit (has s c x.1))
        (if has s a x.1 then o.any (slots s) (ownZ o s e lv a c j) else o.ff)))
def p8bad (o : Ops α) (s : Counts) (e : EdgeVal α) (lv : Slot → α) (a c j : Nat) : α :=
  let b := 3-a-c
  o.or (o.lit (decide (s.size c ≥ 4)))
    (o.or (o.ge 9 (slots s) fun x => o.or (inPlane o s e lv a c j x) (need o s e lv a c j x))
      (o.any (slots s) fun x =>
        if has s b x.1 then o.and (need o s e lv a c j x) (e b (labAt x.1 b) c j) else o.ff))
def extraAxes (o : Ops α) (s : Counts) (e : EdgeVal α) (lv : Slot → α) (a c j n : Nat) : α :=
  o.exactly n (vertices s a ++ [absent]) fun i =>
    o.any (slots s) fun x =>
      if labAt x.1 a = i then extra o s e lv a c j x else o.ff
def seven (o : Ops α) (s : Counts) (e : EdgeVal α) (lv : Slot → α) (a c j : Nat) : α :=
  let L := slots s
  let X := o.any L (ownX o s e lv a c j)
  let ex := extra o s e lv a c j
  let b := planeB o s e lv a c j
  let same := o.any L fun x => if has s a x.1 then
    o.and (b x) (o.any L fun y => if labAt y.1 a = labAt x.1 a then ex y else o.ff) else o.ff
  o.and (o.exactly 7 L (inPlane o s e lv a c j))
    (o.or (o.and X (o.and (Signal.bmissCount o s e a c j 2) (o.and (o.exactly 1 L ex) same)))
      (o.and (Signal.bmissCount o s e a c j 1) (o.and (o.exactly 4 L ex)
        (o.or (o.and X (extraAxes o s e lv a c j 2))
          (o.and (o.neg X) (extraAxes o s e lv a c j 3))))))
def twoMiss (o : Ops α) (s : Counts) (e : EdgeVal α) (lv : Slot → α) (a c j : Nat) : α :=
  let L := slots s
  let b := 3-a-c
  let ip := inPlane o s e lv a c j
  let ib := planeB o s e lv a c j
  let z := ownZ o s e lv a c j
  o.and (o.ge 6 L ip) (o.and (o.le 7 L ip)
    (o.and (Signal.bmissCount o s e a c j 2) (o.and (o.exactly 1 L z)
      (o.any (vertices s a) fun i =>
        let two := fun x : Slot => if labAt x.1 a = i then ib x else o.ff
        o.and (o.any L fun x => if labAt x.1 a = i then z x else o.ff)
        (o.and (o.exactly 2 L two)
          (o.and (o.exactly 2 (vertices s b) fun h =>
            o.any L fun x => if labAt x.1 b = h then two x else o.ff)
            (o.any ((vertices s c).filter (· != j)) fun k =>
              o.all (vertices s b) fun h => o.implies (Signal.miss o e b h c j)
                (o.any L fun x =>
                  if labAt x.1 b = h && labAt x.1 a != i && labAt x.1 c = k then ib x else o.ff))))))))
def planeBadAt (o : Ops α) (s : Counts) (e : EdgeVal α) (lv : Slot → α) (a c j : Nat) : α :=
  o.or (o.ge 9 (slots s) (inPlane o s e lv a c j))
    (o.and (p8bad o s e lv a c j)
      (o.or (o.exactly 8 (slots s) (inPlane o s e lv a c j))
        (o.or (seven o s e lv a c j) (twoMiss o s e lv a c j))))
def forcedEight (o : Ops α) (s : Counts) (e : EdgeVal α) (lv : Slot → α) (a c j : Nat) : α :=
  o.and (seven o s e lv a c j) (o.exactly 1 (slots s) (need o s e lv a c j))
def planeBad (o : Ops α) (s : Counts) (e : EdgeVal α) (lv : Slot → α) : α :=
  o.or (o.any orient fun ac =>
      o.any (vertices s ac.2) fun j => planeBadAt o s e lv ac.1 ac.2 j)
    (o.any orient fun ac => if s.size ac.1 = 2 then
      o.any (choose2 (vertices s ac.2)) fun jk =>
        o.and (forcedEight o s e lv ac.1 ac.2 jk.1) (forcedEight o s e lv ac.1 ac.2 jk.2)
      else o.ff)

def value (o : Ops α) (s : Counts) (e : EdgeVal α) (lv : Slot → α) (a : Atom) : α :=
  match a with
  | .shape => shape o s e lv
  | .plane a c j => o.neg (planeBadAt o s e lv a c j)
  | a => a.value o s e

theorem value_eq (o : Ops α) (s : Counts) (e : EdgeVal α) (a : Atom) :
    value o s e (Signal.live o s e) a = a.value o s e := by
  cases a <;> rfl

end MemoSignal

/-- Entries carry their proof of exact equality. The lookup fallback retains
the original function for any coordinate not explicitly cached. -/
structure MemoEntry {β α : Type} (f : β → α) where
  key : β
  val : α
  eq_val : val = f key

def memoLookup {β α : Type} [DecidableEq β] (f : β → α) :
    List (MemoEntry f) → β → α
  | [] => f
  | x::xs => fun k => if k=x.key then x.val else memoLookup f xs k

theorem memoLookup_eq {β α : Type} [DecidableEq β] (f : β → α) (L : List (MemoEntry f)) :
    memoLookup f L = f := by
  funext k
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change (if k=x.key then x.val else memoLookup f xs k)=f k
    split
    · rename_i hh
      rw [hh,x.eq_val]
    · exact ih

def cachedEdge (s : Counts) (ab : Nat) (I : List (MemoEntry (sliceInput s ab))) : EdgeVal Nat :=
  edgeVal (Ops.packed (2^suffixBits s)) s (memoLookup (sliceInput s ab) I)
def cachedLive (s : Counts) (ab : Nat) (I : List (MemoEntry (sliceInput s ab))) : Slot→Nat :=
  Signal.live (Ops.packed (2^suffixBits s)) s (cachedEdge s ab I)
def cachedAtomWord (s : Counts) (ab : Nat) (I : List (MemoEntry (sliceInput s ab)))
    (L : List (MemoEntry (cachedLive s ab I))) (a : Atom) : Nat :=
  MemoSignal.value (Ops.packed (2^suffixBits s)) s (cachedEdge s ab I)
    (memoLookup (cachedLive s ab I) L) a

theorem cachedAtomWord_eq (s : Counts) (ab : Nat) (I : List (MemoEntry (sliceInput s ab)))
    (L : List (MemoEntry (cachedLive s ab I))) (a : Atom) :
    cachedAtomWord s ab I L a=atomWord s ab a := by
  unfold cachedAtomWord
  rw [memoLookup_eq]
  unfold cachedLive
  rw [MemoSignal.value_eq]
  unfold cachedEdge atomWord
  rw [memoLookup_eq]

end M3Graph
