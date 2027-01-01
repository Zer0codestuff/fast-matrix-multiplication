import LowBase
namespace M3Graph.Signal
variable (o : Ops α) (s : Counts) (e : EdgeVal α)
def outerForced333 : α :=
  o.all [(0,1),(1,2),(2,0)] fun ab =>
    let a := ab.1
    let b := ab.2
    let c := 3-a-b
    o.all (choose2 (vertices s a)) fun pq =>
      o.all (choose2 (vertices s b)) fun uv =>
        let x := o.and (e a pq.1 b uv.1) (e a pq.2 b uv.2)
        let y := o.and (e a pq.1 b uv.2) (e a pq.2 b uv.1)
        o.implies (o.neg (o.eq x y)) (o.le 15 (slots s) fun l =>
          if has s c l.1 || labAt l.1 a = pq.1 || labAt l.1 a = pq.2 ||
            labAt l.1 b = uv.1 || labAt l.1 b = uv.2
          then live o s e l else o.ff)
def rect333 : α :=
  o.all [(0,1),(1,2),(2,0)] fun ab =>
    let a := ab.1
    let b := ab.2
    let c := 3-a-b
    o.all (vertices s b) fun j =>
      o.all (vertices s c) fun k =>
        o.all (choose2 ((vertices s b).filter (· != j))) fun pq =>
          o.all (choose2 ((vertices s c).filter (· != k))) fun uv =>
            let x := o.and (e b pq.1 c uv.1) (e b pq.2 c uv.2)
            let y := o.and (e b pq.1 c uv.2) (e b pq.2 c uv.1)
            o.implies (o.neg (o.eq x y)) (o.le 20
              ((slots s).map Sum.inl ++ (vertices s a).map Sum.inr)
              (fun x => match x with
                | .inl l => live o s e l
                | .inr i => o.or (e a i b j) (e a i c k)))
def accept333 : α := o.and (matchOK o s e) (o.and (accept o s e) (o.and (outerForced333 o s e) (rect333 o s e)))

variable {o' : Ops γ} {f : α → γ} (h : Ops.Hom o o' f)
include h
set_option linter.unusedSimpArgs false
omit h in private theorem f_ite333 (p : Prop) [Decidable p] (x y : α) :
    f (if p then x else y) = if p then f x else f y := by split <;> rfl

theorem map_outerForced333 :
    f (outerForced333 o s e) = outerForced333 o' s (fun a i b j => f (e a i b j)) := by
  simp only [outerForced333,h.map_all,h.and,h.neg,h.map_eq,h.map_implies,h.map_le,
    Function.comp_def, f_ite333 (f:=f),map_live h,h.ff]

theorem map_rect333 :
    f (rect333 o s e) = rect333 o' s (fun a i b j => f (e a i b j)) := by
  simp only [rect333,h.map_all,h.and,h.neg,h.map_eq,h.map_implies,h.map_le,
    Function.comp_def,h.or]
  congr 1
  funext ab
  congr 1
  funext j
  congr 1
  funext k
  congr 1
  funext pq
  congr 1
  funext uv
  congr 1
  congr 1
  funext x
  cases x <;> simp [map_live h,h.or]

theorem map_accept333 :
    f (accept333 o s e) = accept333 o' s (fun a i b j => f (e a i b j)) := by
  simp only [accept333,h.and,map_accept h,map_matchOK o s e h,map_outerForced333 o s e h,map_rect333 o s e h]

end M3Graph.Signal
