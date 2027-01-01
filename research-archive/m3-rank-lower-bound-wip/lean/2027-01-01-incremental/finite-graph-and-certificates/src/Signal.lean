import Words
import CountSemantics
import Data222
namespace M3Graph

abbrev EdgeVal (α : Type) := Nat → Nat → Nat → Nat → α
abbrev Slot := Label × Nat

def pairSlots (s : Counts) : List Label :=
  (pairs (vertices s 0) (vertices s 1)).map (fun ij => (ij.1,ij.2,absent)) ++
  (pairs (vertices s 1) (vertices s 2)).map (fun ij => (absent,ij.1,ij.2)) ++
  (pairs (vertices s 2) (vertices s 0)).map (fun ij => (ij.2,absent,ij.1))
def baseSlots (s : Counts) : List Label := triples s ++ pairSlots s
def slots (s : Counts) : List Slot :=
  (baseSlots s).map (fun l => (l,0)) ++
  axes.flatMap fun a => (vertices s a).flatMap fun i =>
    (List.range 3).map fun j => (singleton a i, j+1)

namespace Signal
variable (o : Ops α) (s : Counts) (e : EdgeVal α)

def tri (l : Label) : α :=
  o.and (e 0 l.1 1 l.2.1) (o.and (e 1 l.2.1 2 l.2.2) (e 2 l.2.2 0 l.1))
def triOver (a i b j : Nat) : List Label :=
  (triples s).filter fun l => labAt l a == i && labAt l b == j
def pairLive (l : Label) : α :=
  let a := if has s 0 l then 0 else 1
  let b := if has s 2 l then 2 else 1
  let i := labAt l a
  let j := labAt l b
  o.and (e a i b j) (o.neg (o.any (triOver s a i b j) (tri o e)))
def baseLive (l : Label) : α :=
  if axes.all (fun a => has s a l) then tri o e l else pairLive o s e l
def stationBase (a i : Nat) : List Label :=
  (baseSlots s).filter fun l => labAt l a == i
def live (x : Slot) : α :=
  if x.2 = 0 then baseLive o s e x.1 else
    let a := if has s 0 x.1 then 0 else if has s 1 x.1 then 1 else 2
    o.le (3-x.2) (stationBase s a (labAt x.1 a)) (baseLive o s e)
def shape : α :=
  o.and (o.all orient fun ab =>
    o.all (pairs (vertices s ab.1) (vertices s ab.2)) fun ij =>
      o.le 1 (triOver s ab.1 ij.1 ab.2 ij.2) (tri o e))
    (o.and (o.all axes fun a =>
      o.all (vertices s a) fun i =>
        o.le 3 (stationBase s a i) (baseLive o s e))
      (o.le 21 (slots s) (live o s e)))

def miss (k i d j : Nat) : α := o.neg (e k i d j)
def ann (l : Label) (k d j : Nat) : α :=
  let a := 3-k-d
  o.or (if has s k l then miss o e k (labAt l k) d j else o.ff)
    (if has s a l && labAt l d != j then e a (labAt l a) d j else o.ff)
def annEq (l : Label) (k d i : Nat) : α :=
  o.all (vertices s d) fun j => o.eq (ann o s e l k d j) (miss o e k i d j)
def annPair (l : Label) (k d : Nat) (ij : Nat × Nat) : α :=
  o.and (ann o s e l k d ij.1) (ann o s e l k d ij.2)
def slotAnnOK (l : Label) (k d : Nat) : α :=
  o.and (o.le 2 (vertices s d) (ann o s e l k d))
    (o.and (if has s d l then o.neg (ann o s e l k d (labAt l d)) else o.tt)
      (if has s k l then
        o.all (vertices s d) fun j => o.implies (ann o s e l k d j) (miss o e k (labAt l k) d j)
       else o.implies (o.exactly 2 (vertices s d) (ann o s e l k d))
         (o.all (vertices s k) fun i => o.neg (annEq o s e l k d i))))
def axisOK : α :=
  o.all orient fun kd =>
    let k := kd.1
    let d := kd.2
    o.and (o.all (vertices s k) fun i => o.le 2 (vertices s d) (miss o e k i d))
      (o.and (o.all (slots s) fun x => o.implies (live o s e x) (slotAnnOK o s e x.1 k d))
        (o.and (o.all (vertices s d) fun j => o.le 8 (slots s) fun x =>
          o.and (live o s e x) (ann o s e x.1 k d j))
          (o.all (choose2 (vertices s d)) fun ij => o.le 3 (slots s) fun x =>
            o.and (live o s e x) (annPair o s e x.1 k d ij))))

def inPlane (a c j : Nat) (x : Slot) : α :=
  let b := 3-a-c
  let l := x.1
  o.and (live o s e x)
    (o.or (if has s b l then miss o e b (labAt l b) c j else o.ff)
          (if has s a l && labAt l c != j then e a (labAt l a) c j else o.ff))
def ownX (a c j : Nat) (x : Slot) : α :=
  if labAt x.1 c == j && !(has s a x.1) then live o s e x else o.ff
def ownZ (a c j : Nat) (x : Slot) : α :=
  if labAt x.1 c == j && has s a x.1 then live o s e x else o.ff
def bmiss (a c j : Nat) (x : Slot) : α :=
  let b := 3-a-c
  if has s b x.1 then miss o e b (labAt x.1 b) c j else o.ff
def planeB (a c j : Nat) (x : Slot) : α :=
  o.and (inPlane o s e a c j x) (bmiss o s e a c j x)
def extra (a c j : Nat) (x : Slot) : α :=
  o.and (inPlane o s e a c j x) (o.neg (bmiss o s e a c j x))
def need (a c j : Nat) (x : Slot) : α :=
  if labAt x.1 c == j then o.ff else
    o.and (live o s e x) (o.and (o.neg (inPlane o s e a c j x))
      (o.or (o.lit (has s c x.1))
        (if has s a x.1 then o.any (slots s) (ownZ o s e a c j) else o.ff)))
def p8bad (a c j : Nat) : α :=
  let b := 3-a-c
  o.or (o.lit (decide (s.size c ≥ 4)))
    (o.or (o.ge 9 (slots s) fun x => o.or (inPlane o s e a c j x) (need o s e a c j x))
      (o.any (slots s) fun x =>
        if has s b x.1 then o.and (need o s e a c j x) (e b (labAt x.1 b) c j) else o.ff))
def extraAxes (a c j n : Nat) : α :=
  o.exactly n (vertices s a ++ [absent]) fun i =>
    o.any (slots s) fun x =>
      if labAt x.1 a = i then extra o s e a c j x else o.ff
def bmissCount (a c j n : Nat) : α :=
  o.exactly n (vertices s (3-a-c)) (fun v => miss o e (3-a-c) v c j)
def seven (a c j : Nat) : α :=
  let L := slots s
  let X := o.any L (ownX o s e a c j)
  let ex := extra o s e a c j
  let b := planeB o s e a c j
  let same := o.any L fun x => if has s a x.1 then
    o.and (b x) (o.any L fun y => if labAt y.1 a = labAt x.1 a then ex y else o.ff) else o.ff
  o.and (o.exactly 7 L (inPlane o s e a c j))
    (o.or (o.and X (o.and (bmissCount o s e a c j 2) (o.and (o.exactly 1 L ex) same)))
      (o.and (bmissCount o s e a c j 1) (o.and (o.exactly 4 L ex)
        (o.or (o.and X (extraAxes o s e a c j 2))
          (o.and (o.neg X) (extraAxes o s e a c j 3))))))
def twoMiss (a c j : Nat) : α :=
  let L := slots s
  let b := 3-a-c
  let ip := inPlane o s e a c j
  let ib := planeB o s e a c j
  let z := ownZ o s e a c j
  o.and (o.ge 6 L ip) (o.and (o.le 7 L ip)
    (o.and (bmissCount o s e a c j 2) (o.and (o.exactly 1 L z)
      (o.any (vertices s a) fun i =>
        let two := fun x : Slot => if labAt x.1 a = i then ib x else o.ff
        o.and (o.any L fun x => if labAt x.1 a = i then z x else o.ff)
        (o.and (o.exactly 2 L two)
          (o.and (o.exactly 2 (vertices s b) fun h =>
            o.any L fun x => if labAt x.1 b = h then two x else o.ff)
            (o.any ((vertices s c).filter (· != j)) fun k =>
              o.all (vertices s b) fun h => o.implies (miss o e b h c j)
                (o.any L fun x =>
                  if labAt x.1 b = h && labAt x.1 a != i && labAt x.1 c = k then ib x else o.ff))))))))
def planeBadAt (a c j : Nat) : α :=
  o.or (o.ge 9 (slots s) (inPlane o s e a c j))
    (o.and (p8bad o s e a c j)
      (o.or (o.exactly 8 (slots s) (inPlane o s e a c j))
        (o.or (seven o s e a c j) (twoMiss o s e a c j))))
def forcedEight (a c j : Nat) : α :=
  o.and (seven o s e a c j) (o.exactly 1 (slots s) (need o s e a c j))
def planeBad : α :=
  o.or (o.any orient fun ac =>
      o.any (vertices s ac.2) fun j => planeBadAt o s e ac.1 ac.2 j)
    (o.any orient fun ac => if s.size ac.1 = 2 then
      o.any (choose2 (vertices s ac.2)) fun jk =>
        o.and (forcedEight o s e ac.1 ac.2 jk.1) (forcedEight o s e ac.1 ac.2 jk.2)
      else o.ff)
def accept : α := o.and (shape o s e) (o.and (axisOK o s e) (o.neg (planeBad o s e)))

end Signal
end M3Graph
