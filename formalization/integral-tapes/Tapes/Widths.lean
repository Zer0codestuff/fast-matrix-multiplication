module
public import Tapes.Laurent

/-! Integral corner tapes from short-rectangular-all-fields. The two
alternative width-seven inputs are credited to @legallydav1dpro on X. -/
@[expose] public section
namespace Tapes.Laurent

def corner1 : Tape := [
  ([⟨21,0,false⟩],[⟨11,0,false⟩],[⟨21,0,false⟩]),
  ([⟨21,0,false⟩],[⟨12,0,false⟩],[⟨22,0,false⟩])]

def corner2 : Tape := [
  ([⟨12,0,false⟩],[⟨21,0,false⟩,⟨22,0,false⟩],[⟨11,0,false⟩,⟨22,-1,false⟩]),
  ([⟨12,0,true⟩,⟨22,1,false⟩],[⟨22,0,false⟩],[⟨11,0,false⟩,⟨12,0,true⟩,⟨22,-1,false⟩]),
  ([⟨21,0,false⟩],[⟨12,1,false⟩,⟨21,0,false⟩],[⟨21,-1,false⟩,⟨22,-1,false⟩]),
  ([⟨21,0,false⟩,⟨22,1,true⟩],[⟨11,1,false⟩,⟨12,1,true⟩,⟨21,0,true⟩],[⟨21,-1,false⟩]),
  ([⟨12,0,true⟩,⟨21,0,true⟩],[⟨21,0,false⟩],[⟨22,-1,false⟩])]

def corner3 : Tape := [
  ([⟨21,-1,true⟩,⟨22,0,false⟩],[⟨12,2,true⟩,⟨21,0,false⟩,⟨21,1,true⟩,⟨22,1,false⟩,⟨31,-1,false⟩],[⟨11,1,false⟩,⟨21,0,false⟩,⟨22,-1,false⟩]),
  ([⟨12,-1,false⟩,⟨21,-1,false⟩,⟨22,0,true⟩,⟨23,2,true⟩],[⟨21,0,false⟩,⟨31,-1,false⟩],[⟨11,1,false⟩,⟨22,-1,false⟩]),
  ([⟨12,-1,false⟩,⟨13,0,true⟩,⟨21,0,false⟩,⟨22,1,true⟩],[⟨31,-1,false⟩,⟨32,-1,true⟩],[⟨21,-1,false⟩,⟨22,-1,false⟩]),
  ([⟨12,-1,true⟩,⟨22,1,false⟩,⟨22,2,false⟩,⟨23,2,false⟩],[⟨22,0,false⟩,⟨32,-1,false⟩],[⟨12,1,true⟩,⟨22,-1,false⟩]),
  ([⟨12,-1,false⟩,⟨21,0,false⟩,⟨22,1,true⟩],[⟨21,0,true⟩,⟨22,0,false⟩,⟨31,-1,true⟩,⟨32,-1,false⟩],[⟨22,-1,false⟩]),
  ([⟨21,0,false⟩,⟨22,2,false⟩],[⟨11,1,false⟩,⟨12,2,true⟩,⟨21,0,false⟩,⟨21,1,true⟩,⟨22,1,false⟩,⟨32,-1,false⟩],[⟨21,-1,false⟩]),
  ([⟨12,-1,true⟩,⟨13,0,false⟩,⟨22,1,false⟩,⟨22,2,false⟩],[⟨32,-1,false⟩],[⟨12,1,false⟩,⟨21,-1,true⟩,⟨22,-1,true⟩]),
  ([⟨12,-1,true⟩,⟨13,0,false⟩,⟨23,2,false⟩],[⟨31,-1,false⟩],[⟨11,1,false⟩,⟨21,-1,false⟩,⟨22,-1,false⟩])]

def corner4 : Tape := [
  ([⟨12,-1,false⟩,⟨13,1,false⟩,⟨22,-2,false⟩,⟨24,-1,false⟩],[⟨22,4,true⟩,⟨32,1,false⟩,⟨41,0,false⟩,⟨41,2,false⟩,⟨42,2,true⟩],[⟨12,-2,false⟩,⟨12,2,false⟩,⟨22,-1,true⟩]),
  ([⟨12,-1,false⟩,⟨22,0,false⟩,⟨23,3,true⟩,⟨24,1,false⟩],[⟨32,-1,false⟩,⟨41,0,false⟩,⟨41,2,false⟩],[⟨11,0,false⟩,⟨11,1,false⟩,⟨12,-1,false⟩,⟨21,0,true⟩,⟨21,1,true⟩,⟨22,-2,true⟩]),
  ([⟨12,-1,false⟩,⟨22,-2,false⟩],[⟨12,3,true⟩,⟨21,1,true⟩,⟨22,3,false⟩,⟨31,-1,true⟩,⟨31,1,false⟩,⟨41,0,false⟩,⟨42,2,true⟩],[⟨22,-1,false⟩]),
  ([⟨12,-1,false⟩,⟨22,-1,false⟩,⟨24,0,false⟩],[⟨32,0,true⟩,⟨32,1,true⟩,⟨41,0,true⟩,⟨41,1,true⟩,⟨41,2,true⟩,⟨41,3,true⟩],[⟨11,0,false⟩,⟨12,-2,false⟩,⟨21,0,true⟩,⟨22,-2,true⟩]),
  ([⟨12,-1,false⟩,⟨12,1,true⟩],[⟨21,1,false⟩,⟨21,3,false⟩,⟨31,-1,false⟩,⟨31,0,true⟩,⟨32,-1,true⟩,⟨41,0,true⟩,⟨41,2,true⟩],[⟨11,0,false⟩,⟨21,0,true⟩,⟨22,-2,true⟩,⟨22,-1,false⟩]),
  ([⟨12,-1,false⟩,⟨13,1,true⟩,⟨21,-2,false⟩,⟨22,-2,false⟩],[⟨12,3,false⟩,⟨31,-1,true⟩,⟨31,1,false⟩,⟨31,2,false⟩],[⟨11,0,false⟩,⟨21,1,false⟩,⟨22,-1,false⟩]),
  ([⟨12,-1,false⟩,⟨14,0,false⟩,⟨22,-1,false⟩,⟨24,0,false⟩],[⟨22,3,false⟩,⟨41,0,false⟩],[⟨11,0,false⟩,⟨12,-2,false⟩]),
  ([⟨12,-1,false⟩,⟨13,2,true⟩,⟨22,-1,false⟩],[⟨21,0,false⟩,⟨31,-2,false⟩,⟨31,0,true⟩,⟨41,-1,true⟩],[⟨21,1,false⟩,⟨22,-1,false⟩]),
  ([⟨12,-1,false⟩,⟨13,1,false⟩,⟨14,0,false⟩,⟨22,-2,false⟩,⟨24,-1,false⟩],[⟨41,0,true⟩,⟨42,2,false⟩],[⟨12,-2,false⟩]),
  ([⟨12,-1,false⟩,⟨12,1,true⟩,⟨21,-3,false⟩,⟨22,-3,false⟩],[⟨31,0,false⟩,⟨31,2,true⟩,⟨31,3,true⟩],[⟨11,0,false⟩,⟨22,-1,false⟩]),
  ([⟨21,-2,false⟩,⟨21,0,true⟩,⟨23,0,false⟩],[⟨11,1,false⟩,⟨31,-1,false⟩],[⟨21,1,false⟩])]

def sparse : Tape := [
  ([⟨22,0,false⟩],[⟨22,4,true⟩,⟨32,1,false⟩,⟨41,0,false⟩,⟨42,2,true⟩],[⟨12,-4,false⟩,⟨22,-3,true⟩]),
  ([⟨12,0,false⟩,⟨12,1,false⟩,⟨13,3,false⟩,⟨22,1,false⟩,⟨23,4,true⟩],[⟨32,0,false⟩],[⟨12,-3,false⟩,⟨22,-4,true⟩]),
  ([⟨22,0,false⟩,⟨24,1,true⟩],[⟨12,4,true⟩,⟨21,2,true⟩,⟨22,4,false⟩,⟨31,0,true⟩,⟨41,1,false⟩,⟨42,3,true⟩],[⟨11,-2,false⟩,⟨21,-2,true⟩,⟨22,-4,false⟩]),
  ([⟨12,0,false⟩,⟨22,0,false⟩],[⟨32,0,true⟩,⟨32,1,true⟩,⟨41,0,true⟩],[⟨12,-3,false⟩,⟨22,-3,true⟩]),
  ([⟨12,0,false⟩,⟨13,3,false⟩],[⟨21,2,false⟩,⟨31,0,false⟩,⟨31,1,true⟩,⟨32,0,true⟩,⟨32,2,false⟩],[⟨22,-4,true⟩]),
  ([⟨21,0,false⟩,⟨22,0,false⟩],[⟨12,4,false⟩,⟨31,0,true⟩],[⟨11,-3,false⟩,⟨21,-2,false⟩,⟨22,-4,false⟩]),
  ([⟨12,0,false⟩,⟨14,1,false⟩,⟨22,0,false⟩],[⟨22,3,false⟩,⟨41,0,false⟩],[⟨11,-1,false⟩,⟨12,-3,false⟩]),
  ([⟨12,0,false⟩,⟨22,0,false⟩,⟨24,1,true⟩],[⟨21,2,false⟩,⟨31,0,false⟩,⟨41,1,true⟩],[⟨11,-2,false⟩,⟨22,-4,false⟩]),
  ([⟨14,2,false⟩,⟨22,0,false⟩],[⟨41,0,true⟩,⟨42,2,false⟩],[⟨11,-1,false⟩,⟨12,-4,false⟩,⟨21,-1,true⟩]),
  ([⟨12,1,true⟩,⟨13,3,false⟩,⟨13,4,true⟩,⟨21,0,false⟩,⟨22,0,false⟩],[⟨31,0,false⟩],[⟨11,-3,false⟩,⟨22,-4,false⟩]),
  ([⟨21,0,false⟩,⟨23,2,false⟩,⟨24,1,false⟩],[⟨11,2,false⟩,⟨31,0,false⟩],[⟨21,-2,false⟩])]

def termwise : Tape := [
  ([⟨12,-1,false⟩,⟨13,1,false⟩,⟨22,-2,false⟩,⟨24,-1,false⟩],[⟨22,4,true⟩,⟨32,1,false⟩,⟨41,0,false⟩,⟨41,2,false⟩,⟨41,4,false⟩,⟨42,2,true⟩],[⟨12,-2,false⟩,⟨22,-1,true⟩]),
  ([⟨12,-1,false⟩,⟨22,0,false⟩,⟨23,3,true⟩,⟨24,1,false⟩],[⟨32,-1,false⟩,⟨41,0,false⟩,⟨41,2,false⟩],[⟨11,0,false⟩,⟨11,1,false⟩,⟨12,-1,false⟩,⟨21,0,true⟩,⟨21,1,true⟩,⟨22,-2,true⟩]),
  ([⟨12,-1,false⟩,⟨22,-2,false⟩],[⟨12,3,true⟩,⟨21,1,true⟩,⟨22,3,false⟩,⟨31,-1,true⟩,⟨31,1,false⟩,⟨41,0,false⟩,⟨42,2,true⟩],[⟨22,-1,false⟩]),
  ([⟨12,-1,false⟩,⟨22,-1,false⟩,⟨24,0,false⟩],[⟨32,0,true⟩,⟨32,1,true⟩,⟨41,0,true⟩,⟨41,1,true⟩,⟨41,2,true⟩,⟨41,3,true⟩],[⟨11,0,false⟩,⟨12,-2,false⟩,⟨21,0,true⟩,⟨22,-2,true⟩]),
  ([⟨12,-1,false⟩],[⟨21,1,false⟩,⟨31,-1,false⟩,⟨31,0,true⟩,⟨31,1,true⟩,⟨31,2,false⟩,⟨32,-1,true⟩,⟨32,1,false⟩,⟨41,0,true⟩],[⟨11,0,false⟩,⟨21,0,true⟩,⟨22,-2,true⟩,⟨22,-1,false⟩]),
  ([⟨12,-1,false⟩,⟨13,1,true⟩,⟨21,-2,false⟩,⟨22,-2,false⟩],[⟨12,3,false⟩,⟨31,-1,true⟩,⟨31,1,false⟩,⟨31,2,false⟩],[⟨11,0,false⟩,⟨21,1,false⟩,⟨22,-1,false⟩]),
  ([⟨12,-1,false⟩,⟨14,0,false⟩,⟨22,-1,false⟩,⟨24,0,false⟩],[⟨22,3,false⟩,⟨41,0,false⟩],[⟨11,0,false⟩,⟨12,-2,false⟩]),
  ([⟨12,-1,false⟩,⟨13,2,true⟩,⟨22,-1,false⟩],[⟨21,0,false⟩,⟨31,-2,false⟩,⟨31,0,true⟩,⟨41,-1,true⟩],[⟨21,1,false⟩,⟨22,-1,false⟩]),
  ([⟨12,-1,false⟩,⟨13,1,false⟩,⟨14,0,false⟩,⟨22,-2,false⟩,⟨24,-1,false⟩],[⟨41,0,true⟩,⟨42,2,false⟩],[⟨12,-2,false⟩]),
  ([⟨12,-1,false⟩,⟨12,1,true⟩,⟨21,-3,false⟩,⟨22,-3,false⟩],[⟨31,0,false⟩,⟨31,2,true⟩,⟨31,3,true⟩],[⟨11,0,false⟩,⟨22,-1,false⟩]),
  ([⟨21,-2,false⟩,⟨21,0,true⟩,⟨23,0,false⟩],[⟨11,1,false⟩,⟨31,-1,false⟩],[⟨21,1,false⟩])]

def relabel (left slot : ℕ) (a : Atom) : Atom :=
  let r := a.label / 10
  let c := a.label % 10
  let row := if slot == 1 then (if r == 1 then r else r+left-1) else 3-r
  let col := if slot == 0 && c != 1 then c+left-1 else c
  {a with label := 10*row+col}

def join (left : ℕ) (A B : Tape) : Tape :=
  A ++ B.map fun t =>
    (t.1.map (relabel left 0), t.2.1.map (relabel left 1), t.2.2.map (relabel left 2))

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem corner1Valid : valid corner1 1 true = true := by decide +kernel
theorem corner2Valid : valid corner2 2 true = true := by decide +kernel
theorem corner3Valid : valid corner3 3 true = true := by decide +kernel
theorem corner4Valid : valid corner4 4 true = true := by decide +kernel
theorem sparseValid : valid sparse 4 true = true := by decide +kernel
theorem termwiseValid : valid termwise 4 true = true := by decide +kernel
theorem full1 : valid (join 1 corner1 corner1) 1 false = true := by decide +kernel
theorem full2 : valid (join 2 corner2 corner1) 2 false = true := by decide +kernel
theorem full3 : valid (join 2 corner2 corner2) 3 false = true := by decide +kernel
theorem full4 : valid (join 3 corner3 corner2) 4 false = true := by decide +kernel
theorem full5 : valid (join 3 corner3 corner3) 5 false = true := by decide +kernel
theorem full6 : valid (join 4 corner4 corner3) 6 false = true := by decide +kernel
theorem full7 : valid (join 4 corner4 corner4) 7 false = true := by decide +kernel
theorem sparseFull : valid (join 4 sparse sparse) 7 false = true := by decide +kernel
theorem termwiseFull : valid (join 4 termwise termwise) 7 false = true := by decide +kernel

def cost (T : Tape) :=
  ((T.map fun p => p.1.length + p.2.1.length + p.2.2.length).sum, (words T).length)

theorem widthsSeven :
    cost (join 4 corner4 corner4) = (224,804) ∧
    cost (join 4 sparse sparse) = (168,292) ∧
    cost (join 4 termwise termwise) = (224,732) := by decide +kernel

end Tapes.Laurent
