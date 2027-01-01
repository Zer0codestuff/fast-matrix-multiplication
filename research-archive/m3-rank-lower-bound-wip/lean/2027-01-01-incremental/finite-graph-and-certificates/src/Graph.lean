import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Bits

/-! Kernel-checkable finite incidence reflection for the literal M3 atom graph.
This file is the finite combinatorial layer only.  Its predicates are explicit;
the geometric implication from a minimal Brent tape is a separate proof obligation.
No compiler-based decision oracle is used. -/

namespace M3Graph

structure Counts where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Repr

def Counts.size (s : Counts) (i : Nat) : Nat :=
  if i = 0 then s.a else if i = 1 then s.b else s.c

abbrev Axis := Nat
abbrev Label := Nat × Nat × Nat
def absent : Nat := 5
def labAt (l : Label) (i : Nat) : Nat := if i = 0 then l.1 else if i = 1 then l.2.1 else l.2.2
def singleton (i j : Nat) : Label :=
  if i = 0 then (j, absent, absent) else if i = 1 then (absent, j, absent) else (absent, absent, j)
def axes : List Nat := [0,1,2]
def vertices (s : Counts) (i : Nat) : List Nat := List.range (s.size i)
def pairs (xs ys : List Nat) : List (Nat × Nat) := xs.flatMap fun x => ys.map fun y => (x,y)
def orient : List (Nat × Nat) := (pairs axes axes).filter fun ij => ij.1 != ij.2
def triples (s : Counts) : List Label :=
  (vertices s 0).flatMap fun a => (vertices s 1).flatMap fun b => (vertices s 2).map fun c => (a,b,c)

structure Graph where
  ab : Nat
  bc : Nat
  ca : Nat
  deriving DecidableEq, Repr

def Graph.edge (s : Counts) (g : Graph) (i a j b : Nat) : Bool :=
  if i = 0 ∧ j = 1 then g.ab.testBit (a*s.b+b)
  else if i = 1 ∧ j = 0 then g.ab.testBit (b*s.b+a)
  else if i = 1 ∧ j = 2 then g.bc.testBit (a*s.c+b)
  else if i = 2 ∧ j = 1 then g.bc.testBit (b*s.c+a)
  else if i = 2 ∧ j = 0 then g.ca.testBit (a*s.a+b)
  else if i = 0 ∧ j = 2 then g.ca.testBit (b*s.a+a)
  else false

def Graph.bounded (s : Counts) (g : Graph) : Bool :=
  decide (g.ab < 2^(s.a*s.b) ∧ g.bc < 2^(s.b*s.c) ∧ g.ca < 2^(s.c*s.a))

def has (s : Counts) (i : Nat) (x : Label) : Bool := decide (labAt x i < s.size i)
def count (L : List Label) (i j : Nat) : Nat := (L.filter fun l => labAt l i == j).length
def edgeCount (L : List Label) (i a j b : Nat) : Nat :=
  (L.filter fun l => labAt l i == a && labAt l j == b).length

def Graph.triangleList (s : Counts) (g : Graph) : List Label :=
  (triples s).filter fun l =>
    g.edge s 0 l.1 1 l.2.1 && g.edge s 1 l.2.1 2 l.2.2 &&
    g.edge s 2 l.2.2 0 l.1

def Graph.pairLabels (s : Counts) (g : Graph) (tr : List Label) : List Label :=
  let ab := (pairs (vertices s 0) (vertices s 1)).filter fun ij =>
      g.edge s 0 ij.1 1 ij.2 && edgeCount tr 0 ij.1 1 ij.2 == 0
  let bc := (pairs (vertices s 1) (vertices s 2)).filter fun ij =>
      g.edge s 1 ij.1 2 ij.2 && edgeCount tr 1 ij.1 2 ij.2 == 0
  let ca := (pairs (vertices s 2) (vertices s 0)).filter fun ij =>
      g.edge s 2 ij.1 0 ij.2 && edgeCount tr 2 ij.1 0 ij.2 == 0
  ab.map (fun ij => (ij.1,ij.2,absent)) ++
    bc.map (fun ij => (absent,ij.1,ij.2)) ++
    ca.map (fun ij => (ij.2,absent,ij.1))

/-- Unique incidence reconstruction by triangles, remaining edges, and singleton
support completion. Unassigned labels need not be stored, and are counted by r0. -/
def Graph.labels (s : Counts) (g : Graph) : Option (List Label) :=
  let tr := g.triangleList s
  if !(orient.all fun ij => (pairs (vertices s ij.1) (vertices s ij.2)).all
    fun ab => decide (edgeCount tr ij.1 ab.1 ij.2 ab.2 ≤ 1)) then none else
  let base := tr ++ g.pairLabels s tr
  if !(axes.all fun i => (vertices s i).all fun j => decide (count base i j ≤ 3)) then none else
  let singles := axes.flatMap fun i => (vertices s i).flatMap fun j =>
    List.replicate (3-count base i j) (singleton i j)
  let L := base ++ singles
  if L.length ≤ 21 then some L else none

def r0 (L : List Label) : Nat := 21-L.length

/-- Recursive exhaustive matching on row list; used only for dimensions ≤5. -/
def matching (row : Nat → Nat → Bool) (cols : List Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | i::is, used =>
     (cols.filter fun j => !(used.testBit j) && row i j).foldl
       (fun best j => max best (1+matching row cols is (used ||| (1 <<< j))))
       (matching row cols is used)

def Graph.matchOK (s : Counts) (g : Graph) : Bool :=
  [(0,1),(1,2),(2,0)].all fun ij => decide
    (s.size ij.1 + s.size ij.2 - 3 ≤
      matching (g.edge s ij.1 · ij.2 ·) (vertices s ij.2) (vertices s ij.1) 0)

def Graph.missMask (s : Counts) (g : Graph) (k i d : Nat) : Nat :=
  (vertices s d).foldl (fun m j => if g.edge s k i d j then m else m ||| (1 <<< j)) 0
def pop (m : Nat) (n : Nat := 5) : Nat := ((List.range n).filter m.testBit).length

/-- Physical plane union forced by reciprocal station membership. -/
def Graph.plane (s : Counts) (g : Graph) (L : List Label) (a b c j : Nat) : List Label :=
  L.filter fun l =>
    (has s b l && !(g.edge s b (labAt l b) c j)) ||
    (has s a l && g.edge s a (labAt l a) c j && labAt l c != j)

def Graph.planeCap (s : Counts) (g : Graph) (L : List Label) : Bool :=
  orient.all fun ac => (vertices s ac.2).all fun j =>
    decide ((g.plane s L ac.1 (3-ac.1-ac.2) ac.2 j).length ≤ 8)

def Graph.forcedEdge (s : Counts) (g : Graph) : Bool :=
  orient.all fun ab =>
    let c := 3-ab.1-ab.2
    (vertices s ab.1).all fun i =>
      (vertices s ab.2).all fun j =>
        let hits := (vertices s c).filter fun k => g.edge s ab.1 i c k
        let common := hits.filter fun k => g.edge s ab.2 j c k
        !(hits.length == 3 && common.length == 1) || g.edge s ab.1 i ab.2 j

def choose2 (xs : List Nat) : List (Nat × Nat) :=
  (pairs xs xs).filter fun ij => decide (ij.1 < ij.2)

/-- Outer-product projection: complementary 2x2 unique matching forces a
nonzero scalar, and rank9 after removing the other station bank. -/
def Graph.outerOK (s : Counts) (g : Graph) (L : List Label) : Bool :=
  [(0,1),(1,2),(2,0)].all fun ab =>
    let c := 3-ab.1-ab.2
    let candidates := (choose2 (vertices s ab.1)).flatMap fun i =>
      (choose2 (vertices s ab.2)).map fun j => (i,j)
    let tests := candidates.map fun ij =>
      let i := ij.1
      let j := ij.2
      let p := g.edge s ab.1 i.1 ab.2 j.1 && g.edge s ab.1 i.2 ab.2 j.2
      let q := g.edge s ab.1 i.1 ab.2 j.2 && g.edge s ab.1 i.2 ab.2 j.1
      let outside := L.filter fun l => !(has s c l) &&
        labAt l ab.1 != i.1 && labAt l ab.1 != i.2 &&
        labAt l ab.2 != j.1 && labAt l ab.2 != j.2
      (p,q,decide (9 ≤ s.size c + r0 L + outside.length))
    tests.all (fun t => !(t.1 != t.2.1) || t.2.2) &&
      (!(decide (2 ≤ s.size ab.1 + s.size ab.2 - 3)) ||
        tests.any fun t => (t.1 || t.2.1) && t.2.2)

def Graph.excessOK (s : Counts) (L : List Label) : Bool :=
  axes.all fun p =>
    let n := (vertices s p).filter fun i =>
      L.any fun l => l == singleton p i
    decide (2 < n.length ∨ 3 ≤ r0 L)

/-- Mandatory annihilator mask of a label's known physical axes. -/
def Graph.annMask (s : Counts) (g : Graph) (l : Label) (k d : Nat) : Nat :=
  let o := 3-k-d
  let m := if has s k l then g.missMask s k (labAt l k) d else 0
  if has s o l then
    (vertices s d).foldl (fun m j =>
      if j != labAt l d && g.edge s o (labAt l o) d j then m ||| (1 <<< j) else m) m
  else m

def Graph.axisOK (s : Counts) (g : Graph) (L : List Label) : Bool :=
  orient.all (fun kd => (vertices s kd.1).all fun i =>
    decide (pop (g.missMask s kd.1 i kd.2) ≤ 2)) &&
  orient.all fun kd =>
    let k := kd.1
    let d := kd.2
    let masks := L.map fun l => g.annMask s l k d
    L.all (fun l =>
      let m := g.annMask s l k d
      decide (pop m ≤ 2) &&
      (!(has s d l) || !(m.testBit (labAt l d))) &&
      (!(has s k l) || ((vertices s d).all fun j =>
        !(m.testBit j) || !(g.edge s k (labAt l k) d j))) &&
      (has s k l || pop m != 2 ||
        (vertices s k).all fun i => m != g.missMask s k i d)) &&
    (vertices s d).all (fun j => decide ((masks.filter fun m => m.testBit j).length ≤ 8)) &&
    (List.range (2^s.size d)).all (fun m => pop m != 2 ||
      decide ((masks.filter fun x => x == m).length ≤ 3))

/-- The exact incidence filter (a finite sufficient rejection witness).
All mathematical reasons for these tests are recorded separately. -/
def Graph.baseOK (s : Counts) (g : Graph) (L : List Label) : Bool :=
  g.matchOK s && g.planeCap s L && g.forcedEdge s &&
    g.outerOK s L && excessOK s L && g.axisOK s L

def pairMask (s : Counts) (g : Graph) (i j : Nat) : Nat :=
  (pairs (vertices s i) (vertices s j)).foldl
    (fun m ab => if g.edge s i ab.1 j ab.2 then m ||| (1 <<< (ab.1*s.size j+ab.2)) else m) 0

def permsFuel (xs : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => xs.flatMap fun x => (permsFuel (xs.erase x) n).map fun ys => x::ys

def perms (n : Nat) : List (List Nat) := permsFuel (List.range n) n

def permutations (s : Counts) : List (List Nat × List Nat × List Nat) :=
  (perms s.a).flatMap fun a => (perms s.b).flatMap fun b => (perms s.c).map fun c => (a,b,c)

def permAt (ps : List Nat × List Nat × List Nat) (i j : Nat) : Nat :=
  ((if i = 0 then ps.1 else if i = 1 then ps.2.1 else ps.2.2)[j]?).getD absent

def permAxis (ax : List Nat) (i : Nat) : Nat := (ax[i]?).getD 0

/-- The permutation lists map NEW indices to OLD indices.  Axis permutations
only appear when they preserve the count profile. -/
def Graph.relabel (s : Counts) (g : Graph) (ax : List Nat)
    (ps : List Nat × List Nat × List Nat) : Graph :=
  let getMask (i j : Nat) :=
    (pairs (vertices s i) (vertices s j)).foldl
      (fun m ab =>
        if g.edge s (permAxis ax i) (permAt ps i ab.1)
          (permAxis ax j) (permAt ps j ab.2) then
          m ||| (1 <<< (ab.1*s.size j+ab.2))
        else m) 0
  ⟨getMask 0 1, getMask 1 2, getMask 2 0⟩

def axisPerms (s : Counts) : List (List Nat) :=
  (permsFuel axes 3).filter fun ax => axes.all fun i => s.size i == s.size (permAxis ax i)
def Graph.orbit (s : Counts) (g : Graph) : List Graph :=
  (axisPerms s).flatMap fun ax => (permutations s).map fun ps => g.relabel s ax ps
def Graph.key (s : Counts) (g : Graph) : Nat :=
  g.ab * 2^(s.b*s.c + s.c*s.a) + g.bc*2^(s.c*s.a) + g.ca
def Graph.canon (s : Counts) (g : Graph) : Graph :=
  (g.orbit s).foldl (fun best h => if h.key s < best.key s then h else best) g

end M3Graph

