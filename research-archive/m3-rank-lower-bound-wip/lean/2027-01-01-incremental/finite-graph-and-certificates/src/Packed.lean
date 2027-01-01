import Circuit
namespace M3Graph
/-- A Boolean algebra interface for a uniform computation on scalar truth
values or packed finite truth tables. No algebraic assumptions are needed
for the generic program. -/
structure Ops (α : Type) where
  tt : α
  ff : α
  neg : α → α
  and : α → α → α
  or : α → α → α

namespace Ops

def bool : Ops Bool := ⟨true,false,Bool.not,Bool.and,Bool.or⟩
def packed (N : Nat) : Ops Nat := ⟨BExp.full N,0,(BExp.full N ^^^ ·),(· &&& ·),(· ||| ·)⟩
def lit (o : Ops α) (b : Bool) : α := if b then o.tt else o.ff
def all (o : Ops α) (L : List β) (p : β → α) : α := L.foldr (fun x y => o.and (p x) y) o.tt
def any (o : Ops α) (L : List β) (p : β → α) : α := L.foldr (fun x y => o.or (p x) y) o.ff
def implies (o : Ops α) (x y : α) : α := o.or (o.neg x) y
def eq (o : Ops α) (x y : α) : α := o.or (o.and x y) (o.and (o.neg x) (o.neg y))
def countStep (o : Ops α) (row : List α) (x : α) : List α :=
  o.tt :: List.zipWith (fun old lower => o.or old (o.and x lower)) row.tail row
def countRow (o : Ops α) (n : Nat) (L : List β) (p : β → α) : List α :=
  L.foldl (fun row x => o.countStep row (p x)) (o.tt :: List.replicate n o.ff)
def ge (o : Ops α) (n : Nat) (L : List β) (p : β → α) : α :=
  ((o.countRow n L p)[n]?).getD o.ff
def le (o : Ops α) (n : Nat) (L : List β) (p : β → α) : α := o.neg (o.ge (n+1) L p)
def exactly (o : Ops α) (n : Nat) (L : List β) (p : β → α) : α :=
  o.and (o.ge n L p) (o.le n L p)

structure Hom (o : Ops α) (q : Ops γ) (f : α → γ) : Prop where
  tt : f o.tt = q.tt
  ff : f o.ff = q.ff
  neg : ∀ x, f (o.neg x) = q.neg (f x)
  and : ∀ x y, f (o.and x y) = q.and (f x) (f y)
  or : ∀ x y, f (o.or x y) = q.or (f x) (f y)


variable {o : Ops α} {q : Ops γ} {f : α → γ}
variable (h : Hom o q f)
include h

theorem Hom.map_lit (b : Bool) : f (o.lit b) = q.lit b := by
  cases b <;> simp [lit, h.tt, h.ff]
theorem Hom.map_all (L : List β) (p : β → α) :
    f (o.all L p) = q.all L (f ∘ p) := by
  induction L with
  | nil => simp [all, h.tt]
  | cons x xs ih =>
    change f (o.and (p x) (o.all xs p)) = q.and (f (p x)) (q.all xs (f ∘ p))
    rw [h.and,ih]
theorem Hom.map_any (L : List β) (p : β → α) :
    f (o.any L p) = q.any L (f ∘ p) := by
  induction L with
  | nil => simp [any, h.ff]
  | cons x xs ih =>
    change f (o.or (p x) (o.any xs p)) = q.or (f (p x)) (q.any xs (f ∘ p))
    rw [h.or,ih]
theorem Hom.map_implies (x y : α) :
    f (o.implies x y) = q.implies (f x) (f y) := by
  simp [implies,h.or,h.neg]
theorem Hom.map_eq (x y : α) :
    f (o.eq x y) = q.eq (f x) (f y) := by
  simp [eq,h.or,h.and,h.neg]

private theorem map_zip_h (x : α) (xs ys : List α) :
    (List.zipWith (fun old low => o.or old (o.and x low)) xs ys).map f =
      List.zipWith (fun old low => q.or old (q.and (f x) low)) (xs.map f) (ys.map f) := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih => cases ys <;> simp [h.and,h.or,ih]

theorem Hom.map_countStep (row : List α) (x : α) :
    (o.countStep row x).map f = q.countStep (row.map f) (f x) := by
  simp only [countStep, List.map_cons, h.tt, map_zip_h h]
  cases row <;> rfl

private theorem map_fold_count (L : List β) (p : β → α) (row : List α) :
    (L.foldl (fun row x => o.countStep row (p x)) row).map f =
      L.foldl (fun row x => q.countStep row (f (p x))) (row.map f) := by
  induction L generalizing row with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,List.foldl_cons,ih,h.map_countStep]

theorem Hom.map_countRow (n : Nat) (L : List β) (p : β → α) :
    (o.countRow n L p).map f = q.countRow n L (f ∘ p) := by
  simp [countRow,map_fold_count h,h.tt,h.ff,Function.comp_def]
theorem Hom.map_ge (n : Nat) (L : List β) (p : β → α) :
    f (o.ge n L p) = q.ge n L (f ∘ p) := by
  unfold ge
  rw [← h.map_countRow]
  simp only [List.getElem?_map]
  cases (o.countRow n L p)[n]? <;> simp [h.ff]
theorem Hom.map_le (n : Nat) (L : List β) (p : β → α) :
    f (o.le n L p) = q.le n L (f ∘ p) := by
  simp [le,h.neg,h.map_ge]
theorem Hom.map_exactly (n : Nat) (L : List β) (p : β → α) :
    f (o.exactly n L p) = q.exactly n L (f ∘ p) := by
  simp [exactly,h.and,h.map_ge,h.map_le]

omit h in
theorem packedHom (N i : Nat) (hi : i < N) :
    Hom (packed N) bool (fun v => v.testBit i) := by
  constructor <;> simp [packed,bool,BExp.full,hi]
end Ops
end M3Graph
