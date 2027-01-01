import Graph

namespace M3Graph

def distinctAxes (L : List Label) (a : Nat) : Nat :=
  (L.map fun l => labAt l a).eraseDups.length

/-- One witness of the exact audited plane6/7/8 scanner.
The Boolean fields are computed from labels, not supplied by an oracle. -/
def Graph.planeRejectAt (s : Counts) (g : Graph) (L : List Label)
    (a c j : Nat) : Bool :=
  let b := 3-a-c
  let I := g.plane s L a b c j
  let own := L.filter fun l => labAt l c == j
  let X := own.filter fun l => !(has s a l)
  let Z := own.filter fun l => has s a l
  let bm := (vertices s b).filter fun v => !(g.edge s b v c j)
  let B := I.filter fun l => bm.contains (labAt l b)
  let extra := I.filter fun l => !(bm.contains (labAt l b))
  let need := L.filter fun l => !(I.contains l) && labAt l c != j &&
    (has s c l || ((Z.length > 0 || s.size a ≥ 4) && has s a l))
  let p8bad := decide (s.size c ≥ 4 || need.length > 8-I.length) ||
    need.any fun l => has s b l && !(bm.contains (labAt l b))
  if I.length > 8 || (I.length == 8 && p8bad) then true
  else if !p8bad then false
  else if I.length == 7 then
    (X.length > 0 && bm.length == 2 && extra.length == 1 &&
      B.any (fun l => has s a l && extra.any fun e => labAt l a == labAt e a)) ||
    (X.length > 0 && bm.length == 1 && extra.length == 4 && distinctAxes extra a == 2) ||
    (X.isEmpty && bm.length == 1 && extra.length == 4 && distinctAxes extra a == 3)
  else if I.length == 6 && bm.length == 2 && X.length == 2 && Z.length == 1 then
    let ai := labAt (Z.headD (absent,absent,absent)) a
    let bad := I.filter fun l => labAt l a == ai
    bad.length == 2 && distinctAxes bad b == 2 &&
      bm.all (fun h => I.any fun l =>
        labAt l b == h && !(bad.contains l) && has s c l && labAt l c != j &&
          bm.all fun v => g.edge s b v c (labAt l c))
  else false

def Graph.planeReject (s : Counts) (g : Graph) (L : List Label) : Bool :=
  orient.any fun ac => (vertices s ac.2).any fun j => g.planeRejectAt s L ac.1 ac.2 j

def allGraphs (s : Counts) : List Graph :=
  (List.range (2^(s.a*s.b))).flatMap fun ab =>
    (List.range (2^(s.b*s.c))).flatMap fun bc =>
      (List.range (2^(s.c*s.a))).map fun ca => ⟨ab,bc,ca⟩

def lowProfile (s : Counts) (g : Graph) : Bool :=
  match g.labels s with
  | none => false
  | some L => g.axisOK s L && !(g.planeReject s L)

def fullProfile (s : Counts) (g : Graph) : Bool :=
  match g.labels s with
  | none => false
  | some L => g.baseOK s L && !(g.planeReject s L)

def ns222 : Counts := ⟨2,2,2⟩
def old222 : List Graph :=
 [⟨1,1,1⟩,⟨5,3,1⟩,⟨6,5,3⟩,⟨9,6,6⟩,⟨11,6,6⟩,⟨15,6,6⟩,
  ⟨7,6,6⟩,⟨11,7,6⟩,⟨6,6,6⟩,⟨7,7,6⟩,⟨14,11,1⟩,⟨7,10,3⟩,
  ⟨10,11,3⟩,⟨11,11,3⟩,⟨15,11,1⟩,⟨14,11,7⟩,⟨15,10,3⟩]
def cases222 : List Graph := old222.map (Graph.canon ns222 ·)
def direct222 : List Graph := (allGraphs ns222).filter (lowProfile ns222)
def check222Row (ab : Nat) : Bool :=
  (List.range 16).all fun bc => (List.range 16).all fun ca =>
    let g : Graph := ⟨ab,bc,ca⟩
    !lowProfile ns222 g || cases222.contains (g.canon ns222)

end M3Graph

