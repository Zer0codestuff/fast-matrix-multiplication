module
public import Tapes.Projective

/-! On a path of three full cuts, a label swap travels across the middle matrix algebra. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset
open scoped Classical
variable {K V T : Type} [Field K] [AddCommGroup V] [Module K V]
variable {A B C D : Site K V T}

theorem three_swaps {a b c d e f g h : Sq K}
    (ab : a * d = b * c) (bc : c * f = d * e) (cd : e * h = f * g) :
    a * (c * e) * h = b * (c * e) * g ∧
    a * (c * f) * h = b * (c * f) * g ∧
    a * (d * f) * h = b * (d * f) * g := by
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc, mul_assoc c, cd, ← mul_assoc c, bc, ← mul_assoc, ← mul_assoc, ab]
    simp only [mul_assoc]
  · rw [bc, ← mul_assoc, ab, mul_assoc _ e, cd, ← mul_assoc, ← mul_assoc, mul_assoc b c f,bc,mul_assoc b d e]
  · rw [← mul_assoc,ab,mul_assoc b,bc,mul_assoc,mul_assoc d,cd]
    simp only [mul_assoc]

theorem Broad.meet {A B : Site K V Tri} {a b : Form K V} (ha : Broad A a)
    (hb : Broad B b) : ∃ t, a (A.tag t) * b (B.tag t) ≠ 0 := by
  have a0 := ha 0 1 (by decide)
  have a1 := ha 1 2 (by decide)
  have a2 := ha 2 0 (by decide)
  have b0 := hb 0 1 (by decide)
  have b1 := hb 1 2 (by decide)
  have b2 := hb 2 0 (by decide)
  by_contra! h
  have e0 := mul_eq_zero.mp (h 0)
  have e1 := mul_eq_zero.mp (h 1)
  have e2 := mul_eq_zero.mp (h 2)
  grind

section
variable {A B C D : Site K V Tri}
theorem Broad.clip (a : Frame A) (b : Frame B) (c : Frame C) (d : Frame D)
    (ab : Full A B) (bc : Full B C) (cd : Full C D) (t : Tri) :
    ∃ x : Form K V, Broad A x ∧ ∀ i, A.run t x i = 0 := by
  obtain ⟨l,r,s,h⟩ := c.active d cd t
  refine ⟨D.run t d.y l r s • a.x + (-D.run t d.x l r s) • a.y,
    a.broad (by simpa [or_comm] using h),fun i => ?_⟩
  let F := sandwich (A.run t a.x i) (D.run t d.y l) -
    sandwich (A.run t a.y i) (D.run t d.x l)
  have swap (j k : Bit) := three_swaps (a.flip b ab t i j)
    (b.flip c bc t j k) (c.flip d cd t k l)
  have E := b.extend c bc t F
    (fun j k => sub_eq_zero.mpr (swap j k).1)
    (fun j k => sub_eq_zero.mpr (swap j k).2.1)
    (fun j k => sub_eq_zero.mpr (swap j k).2.2)
  ext u v
  have e := congrArg (fun M : Sq K => M u s) (E (Matrix.single v r 1))
  simp only [F, LinearMap.sub_apply, sandwich_apply, Matrix.sub_apply, bridge, Matrix.zero_apply] at e
  simp only [Site.run, map_add, map_smul, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  unfold Site.run at e
  linear_combination e

theorem noDistinct [IsAlgClosed K] (h : Works A B C D)
    (da : Distinct A) (db : Distinct B) (dc : Distinct C) (dd : Distinct D)
    (sa : Sound A) (sb : Sound B) (sc : Sound C) (sd : Sound D)
    (na : ¬ Scalar A) (nb : ¬ Scalar B) (nc : ¬ Scalar C) (nd : ¬ Scalar D) : False := by
  obtain ⟨a⟩ := da.frame
  obtain ⟨b⟩ := db.frame
  obtain ⟨c⟩ := dc.frame
  obtain ⟨d⟩ := dd.frame
  have ab : Full A B := ⟨C,D,h,da.free sb nb,dc.free sd nd⟩
  have bc : Full B C := ⟨D,A,h.rot,db.free sc nc,dd.free sa na⟩
  have cd : Full C D := ⟨A,B,h.rot.rot,dc.free sd nd,da.free sb nb⟩
  have de : Full D A := ⟨B,C,h.rot.rot.rot,dd.free sa na,db.free sc nc⟩
  obtain ⟨x,hx,h0⟩ := Broad.clip a b c d ab bc cd 0
  obtain ⟨y,hy,h1⟩ := Broad.clip b c d a bc cd de 1
  obtain ⟨t,ht⟩ := hx.meet hy
  obtain ⟨z,w,p⟩ := cd.free t
  have hn : tally A B C D x y z w ≠ 0 := by
    rw [← tally_rot,← tally_rot,tally_pick p]
    exact ht
  apply noOne h hn 2
  intro u hu i j k l
  rcases tri_cases u with rfl|rfl|rfl
  · simp [loop,h0]
  · simp [loop,h1]
  · contradiction

end
end Tapes.Cycle
