module
public import Tapes.Blocks

/-! Paired coordinate transformations and the dual directions of a plane section. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix
variable {R S : Type} [CommRing R] [CommRing S]

structure Chart (R : Type) [CommRing R] where
  g : PairMat R
  h : PairMat R
  u : PairMat R
  v : PairMat R
  gu : g * u = 1
  hv : h * v = 1
  ug : u * g = 1
  vh : v * h = 1

def exchange (R : Type) [CommRing R] : PairMat R := !![0,1;1,0]
theorem exchange_sq : exchange R * exchange R = 1 := by
  ext i j
  rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl <;>
    simp [exchange,Matrix.mul_apply,Fin.sum_univ_two]
theorem exchange_tr : (exchange R)ᵀ = exchange R := by
  ext i j
  rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl <;> rfl
theorem exchange_right (A : PairMat R) (i j : Bit) :
    (A * exchange R) i j = A i (rev j) := by
  rcases bits j with rfl|rfl <;> simp [Matrix.mul_apply,exchange,rev,Fin.sum_univ_two]

namespace Chart
variable (G : Chart R)
def reverse : Chart R where
  g := G.g * exchange R
  h := G.h * exchange R
  u := exchange R * G.u
  v := exchange R * G.v
  gu := by rw [Matrix.mul_assoc,← Matrix.mul_assoc (exchange R),exchange_sq,Matrix.one_mul,G.gu]
  hv := by rw [Matrix.mul_assoc,← Matrix.mul_assoc (exchange R),exchange_sq,Matrix.one_mul,G.hv]
  ug := by rw [Matrix.mul_assoc,← Matrix.mul_assoc G.u,G.ug,Matrix.one_mul,exchange_sq]
  vh := by rw [Matrix.mul_assoc,← Matrix.mul_assoc G.v,G.vh,Matrix.one_mul,exchange_sq]
def mirror : Chart R := ⟨G.h,G.g,G.v,G.u,G.hv,G.gu,G.vh,G.ug⟩
def right : Chart R := G.reverse.mirror

def base (i j : Bit) (x : Ax) := G.g x.1 i * G.h x.2 j
def dual (i j : Bit) (x : Ax) := G.u i x.1 * G.v j x.2
def q (x : Ax) := G.base 0 0 x + G.base 1 1 x
def r := G.base 1 0
def y := G.base 0 1
def z := G.base 1 1
def forms (t : R) (x : Ax) : Four R := ⟨G.q x,G.r x + t * G.y x,G.y x,G.z x⟩
def line (t : R) (x : Ax) := G.dual 0 1 x - t * G.dual 1 0 x
def slope (x : Ax) := G.dual 1 1 x - G.dual 0 0 x

theorem rev_q (x : Ax) : G.reverse.q x = G.q x := by
  simp [reverse,q,base,exchange_right,rev,add_comm]
theorem rev_r (x : Ax) : G.reverse.r x = G.y x := by
  simp [reverse,r,y,base,exchange_right,rev]
theorem rev_y (x : Ax) : G.reverse.y x = G.r x := by
  simp [reverse,r,y,base,exchange_right,rev]
theorem right_q (x : Ax) : G.right.q x = G.q x.swap := by
  rw [← G.rev_q]
  simp [right,mirror,q,base,mul_comm]
theorem right_r (x : Ax) : G.right.r x = G.r x.swap := by
  rw [← G.rev_y]
  simp [right,mirror,r,y,base,mul_comm]
theorem right_y (x : Ax) : G.right.y x = G.y x.swap := by
  rw [← G.rev_r]
  simp [right,mirror,r,y,base,mul_comm]

theorem duality (i j k l : Bit) :
    ∑ a, G.dual i j a * G.base k l a =
      (if i = k then (1:R) else 0) * (if j = l then (1:R) else 0) := by
  have he : (G.u*G.g) i k * (G.v*G.h) j l =
      (if i = k then (1:R) else 0) * (if j = l then (1:R) else 0) := by
    rw [G.ug,G.vh,Matrix.one_apply,Matrix.one_apply]
  rw [← he,Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,sum_mul]
  simp only [base,dual,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

def map (f : R →+* S) : Chart S where
  g := G.g.map f
  h := G.h.map f
  u := G.u.map f
  v := G.v.map f
  gu := by rw [← Matrix.map_mul,G.gu]; simp
  hv := by rw [← Matrix.map_mul,G.hv]; simp
  ug := by rw [← Matrix.map_mul,G.ug]; simp
  vh := by rw [← Matrix.map_mul,G.vh]; simp

theorem map_q (f : R →+* S) (x : Ax) : (G.map f).q x = f (G.q x) := by
  simp [Chart.map,q,base]
theorem map_r (f : R →+* S) (x : Ax) : (G.map f).r x = f (G.r x) := by
  simp [Chart.map,r,base]
theorem map_y (f : R →+* S) (x : Ax) : (G.map f).y x = f (G.y x) := by
  simp [Chart.map,y,base]
theorem map_z (f : R →+* S) (x : Ax) : (G.map f).z x = f (G.z x) := by
  simp [Chart.map,z,base]

structure Reduces (O : ValuationSubring L) (A : Chart L) (B : Chart (Red O)) : Prop where
  g : Drops O A.g B.g
  h : Drops O A.h B.h
  u : Drops O A.u B.u
  v : Drops O A.v B.v

namespace Reduces
variable {A : Chart L} {B : Chart (Red O)} (h : Reduces O A B)
theorem exchange' : Drops O (exchange L) (exchange (Red O)) := by
  intro i j
  rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl <;>
    first | exact Falls.one | exact Falls.zero
include h
theorem reverse : Reduces O A.reverse B.reverse :=
  ⟨h.g.mul exchange', h.h.mul exchange',exchange'.mul h.u,exchange'.mul h.v⟩
theorem right : Reduces O A.right B.right :=
  ⟨h.reverse.h,h.reverse.g,h.reverse.v,h.reverse.u⟩
theorem base (i j : Bit) (x : Ax) : Falls O (A.base i j x) (B.base i j x) :=
  (h.g _ _).mul (h.h _ _)
theorem dual (i j : Bit) (x : Ax) : Falls O (A.dual i j x) (B.dual i j x) :=
  (h.u _ _).mul (h.v _ _)
theorem q (x : Ax) : Falls O (A.q x) (B.q x) := (h.base 0 0 x).add (h.base 1 1 x)
end Reduces
end Chart
end Tapes.Rect
