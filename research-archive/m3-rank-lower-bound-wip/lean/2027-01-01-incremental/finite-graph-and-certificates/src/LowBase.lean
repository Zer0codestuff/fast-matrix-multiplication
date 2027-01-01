import CandidateWords
namespace M3Graph.Signal
variable (o : Ops α) (s : Counts) (e : EdgeVal α)

def matchLists (rows cols : List Nat) : Nat → List (List (Nat × Nat))
  | 0 => [[]]
  | k+1 => rows.flatMap fun i => cols.flatMap fun j =>
    (matchLists (rows.erase i) (cols.erase j) k).map ((i,j)::·)
def matchOK : α :=
  o.all [(0,1),(1,2),(2,0)] fun ab =>
    o.any (matchLists (vertices s ab.1) (vertices s ab.2) (s.size ab.1 + s.size ab.2 - 3))
      fun m => o.all m fun ij => e ab.1 ij.1 ab.2 ij.2
def forcedEdge : α :=
  o.all orient fun ab =>
    let c := 3-ab.1-ab.2
    o.all (vertices s ab.1) fun i =>
      o.all (vertices s ab.2) fun j =>
        o.implies (o.and (o.exactly 3 (vertices s c) (e ab.1 i c))
          (o.exactly 1 (vertices s c) fun k => o.and (e ab.1 i c k) (e ab.2 j c k)))
          (e ab.1 i ab.2 j)
def outerGood (a b : Nat) (pq uv : Nat × Nat) : α :=
  let c := 3-a-b
  o.le (s.size c+12) (slots s) fun l =>
    if has s c l.1 || labAt l.1 a = pq.1 || labAt l.1 a = pq.2 ||
      labAt l.1 b = uv.1 || labAt l.1 b = uv.2
    then live o s e l else o.ff
def outerFirst (a b : Nat) (pq uv : Nat × Nat) : α :=
  o.and (e a pq.1 b uv.1) (e a pq.2 b uv.2)
def outerSecond (a b : Nat) (pq uv : Nat × Nat) : α :=
  o.and (e a pq.1 b uv.2) (e a pq.2 b uv.1)
def outerOK : α :=
  o.all [(0,1),(1,2),(2,0)] fun ab =>
    let a := ab.1
    let b := ab.2
    let P := choose2 (vertices s a)
    let Q := choose2 (vertices s b)
    o.and (o.all P fun pq =>
      o.all Q fun uv =>
        o.implies (o.neg (o.eq (outerFirst o e a b pq uv) (outerSecond o e a b pq uv)))
          (outerGood o s e a b pq uv))
      (if 2 ≤ s.size a+s.size b-3 then
        o.any P fun pq => o.any Q fun uv =>
          o.and (o.or (outerFirst o e a b pq uv) (outerSecond o e a b pq uv))
            (outerGood o s e a b pq uv)
      else o.tt)
def excessOK : α :=
  o.or (o.le 18 (slots s) (live o s e))
    (o.all axes fun a =>
      o.ge 3 (vertices s a) fun i => live o s e (singleton a i,1))
def lowAccept : α :=
  o.and (matchOK o s e) (o.and (accept o s e) (o.and (forcedEdge o s e)
    (o.and (outerOK o s e) (excessOK o s e))))

variable {o' : Ops γ} {f : α → γ} (h : Ops.Hom o o' f)
include h
set_option linter.unusedSimpArgs false
omit h in private theorem map_if_low (p : Prop) [Decidable p] (x y : α) :
    f (if p then x else y) = if p then f x else f y := by split <;> rfl
local notation "E" => (fun a i b j => f (e a i b j))
theorem map_matchOK :
    f (matchOK o s e) = matchOK o' s E := by simp only [matchOK,h.map_all,h.map_any,Function.comp_def]
theorem map_forcedEdge :
    f (forcedEdge o s e) = forcedEdge o' s E := by
  simp only [forcedEdge,h.map_all,h.map_implies,h.and,h.map_exactly,Function.comp_def]
theorem map_outerGood (a b : Nat) (pq uv : Nat × Nat) :
    f (outerGood o s e a b pq uv) = outerGood o' s E a b pq uv := by
  simp only [outerGood,h.map_le,Function.comp_def,map_if_low (f:=f),map_live h,h.ff]
theorem map_outerFirst (a b : Nat) (pq uv : Nat × Nat) :
    f (outerFirst o e a b pq uv) = outerFirst o' E a b pq uv := by simp only [outerFirst,h.and]
theorem map_outerSecond (a b : Nat) (pq uv : Nat × Nat) :
    f (outerSecond o e a b pq uv) = outerSecond o' E a b pq uv := by simp only [outerSecond,h.and]
theorem map_outerOK :
    f (outerOK o s e) = outerOK o' s E := by
  simp only [outerOK,h.map_all,h.map_any,Function.comp_def,h.and,h.or,h.neg,h.map_eq,
    h.map_implies,map_outerGood o s e h,map_outerFirst o e h,map_outerSecond o e h,
    map_if_low (f:=f),h.tt]
theorem map_excessOK :
    f (excessOK o s e) = excessOK o' s E := by
  simp only [excessOK,h.or,h.map_le,h.map_all,h.map_ge,Function.comp_def,map_live h]
theorem map_lowAccept :
    f (lowAccept o s e) = lowAccept o' s E := by
  simp only [lowAccept,h.and,map_accept h,map_matchOK o s e h,map_forcedEdge o s e h,
    map_outerOK o s e h,map_excessOK o s e h]
end M3Graph.Signal
