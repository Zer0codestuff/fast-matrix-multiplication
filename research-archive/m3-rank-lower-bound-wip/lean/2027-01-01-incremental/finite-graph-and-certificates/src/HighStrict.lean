import HighCandidates
namespace M3Graph

structure PlaneInfo where
  I : List Label
  X : List Label
  Z : List Label
  bm : List Nat
  B : List Label
  extra : List Label
  need : List Label
  bad8 : Bool

def Graph.planeInfo (s : Counts) (g : Graph) (L : List Label) (a c j : Nat) : PlaneInfo :=
  let b := 3-a-c
  let I := g.plane s L a b c j
  let own := L.filter fun l => labAt l c == j
  let X := own.filter fun l => !(has s a l)
  let Z := own.filter fun l => has s a l
  let bm := (vertices s b).filter fun v => !(g.edge s b v c j)
  let B := I.filter fun l => bm.contains (labAt l b)
  let extra := I.filter fun l => !(bm.contains (labAt l b))
  let need := L.filter fun l => !(I.contains l) && labAt l c != j &&
    (has s c l || (!Z.isEmpty && has s a l))
  let bad8 := decide (s.size c ≥ 4 || I.length+need.length>8) ||
    need.any fun l => has s b l && !(bm.contains (labAt l b))
  ⟨I,X,Z,bm,B,extra,need,bad8⟩

def PlaneInfo.seven (s : Counts) (w : PlaneInfo) (a : Nat) : Bool :=
  w.I.length == 7 &&
    ((!w.X.isEmpty && w.bm.length == 2 && w.extra.length == 1 &&
      w.B.any (fun l => has s a l && w.extra.any fun e => labAt l a == labAt e a)) ||
      (w.bm.length == 1 && w.extra.length == 4 &&
        ((!w.X.isEmpty && distinctAxes w.extra a == 2) ||
          (w.X.isEmpty && distinctAxes w.extra a == 3))))

def PlaneInfo.twoMiss (s : Counts) (w : PlaneInfo) (a c j : Nat) : Bool :=
  let b := 3-a-c
  let ai := labAt (w.Z.headD (absent,absent,absent)) a
  let two := w.B.filter fun l => labAt l a == ai
  decide (6≤w.I.length ∧ w.I.length≤7) &&
    w.bm.length == 2 && w.Z.length == 1 && two.length == 2 &&
    distinctAxes two b == 2 &&
    (vertices s c).any fun k => k != j && w.bm.all fun h =>
      w.B.any fun l => labAt l b == h && labAt l a != ai && labAt l c == k

def Graph.strictPlaneBad (s : Counts) (g : Graph) (L : List Label) : Bool :=
  (orient.any fun ac => (vertices s ac.2).any fun j =>
    let w := g.planeInfo s L ac.1 ac.2 j
    decide (8 < w.I.length) ||
      (w.bad8 && (w.I.length == 8 || w.seven s ac.1 || w.twoMiss s ac.1 ac.2 j))) ||
  (orient.any fun ac => s.size ac.1 == 2 &&
    (choose2 (vertices s ac.2)).any fun jk =>
      let x := g.planeInfo s L ac.1 ac.2 jk.1
      let y := g.planeInfo s L ac.1 ac.2 jk.2
      x.seven s ac.1 && x.need.length == 1 && y.seven s ac.1 && y.need.length == 1)

def Graph.strictRemaining (s : Counts) (g : Graph) : Bool :=
  match g.labels s with
  | none => false
  | some L => g.axisOK s L && !(g.strictPlaneBad s L)

def highCheck (s : Counts) (A : List Nat) : Bool :=
  (highAtA s A).all fun g => !(g.strictRemaining s)

theorem highCheck_cover (s : Counts) (A : List Nat) (g : Graph)
    (hh : highCheck s A=true) (hg : g∈highAtA s A) : g.strictRemaining s=false := by
  have h := List.all_eq_true.mp hh g hg
  simpa using h

def highCheckAll (s : Counts) : Bool :=
  (canonHitRows s.a s.c).all (highCheck s)

theorem highCheckAll_cover (s : Counts) (g : Graph) (h : highCheckAll s=true)
    (hg : g ∈ highCanonical s) : g.strictRemaining s=false := by
  rcases List.mem_flatMap.mp hg with ⟨A,hA,hg⟩
  exact highCheck_cover s A g (List.all_eq_true.mp h A hA) hg

end M3Graph
