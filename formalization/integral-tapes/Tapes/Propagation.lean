module
public import Tapes.Distinct

/-! A specified return label propagates through a full edge with separating functionals. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset
open scoped Classical
variable {K V T : Type} [Field K] [AddCommGroup V] [Module K V]
variable {A B C D : Site K V T}

def Separates (A B : Site K V T) (s : T) :=
  ∀ u, u ≠ s → ∃ a b, Pick A B u a b ∧ a (A.tag s) = 0

def Outside (A : Site K V T) (t s : T) :=
  ∃ (a : Form K V) (i : Bit), a (A.tag s) = 0 ∧ A.run t a i ≠ 0

def Active (A : Site K V T) (t : T) (a : Form K V) :=
  ∃ i : Bit, A.run t a i ≠ 0

theorem separate {A B : Site K V Tri} {s : Tri} (ha : Solo A s) (hb : Off B s) :
    Separates A B s := by
  intro u hu
  obtain ⟨v,hv,vs⟩ := three hu
  obtain ⟨a,hau,has⟩ := (ha u hu).read
  obtain ⟨b,hbu,hbv⟩ := (hb u v hu vs hv.symm).read
  refine ⟨a,b,fun t => ?_,has⟩
  rcases exhaust hu hv.symm vs.symm t with rfl|rfl|rfl <;> simp_all
  grind

theorem separate₂ {A B : Site K V Bit} {s : Bit} (ha : Solo A s) (hb : Sound B) :
    Separates A B s := by
  intro u hu
  obtain ⟨a,ha,hs⟩ := (ha u hu).read
  obtain ⟨b,hb⟩ := read_one (K:=K) (hb u)
  refine ⟨a,b,fun t => ?_,hs⟩
  have ht : t = u ∨ t = s := by
    rcases bit_cases t with rfl|rfl <;> rcases bit_cases s with rfl|rfl <;>
      rcases bit_cases u with rfl|rfl <;> first | decide | contradiction
  rcases ht with rfl|rfl <;> simp_all

variable [Fintype T]
theorem Full.selected (h : Full A B) {a b : Form K V} {s : T}
    (p : Pick A B s a b) (t : T) (i j : Bit) :
    A.run t a i * B.run t b j = h.free.sel.atTag t (s,i,j) := by
  rw [h.recover]
  unfold Pick at p
  simp_rw [p]
  simp

theorem Full.outside [IsAlgClosed K] (h : Full A B) (t : T) {s : T} (sep : Separates A B s) :
    Outside A t s := by
  by_contra e
  apply h.plural t s
  intro u hu i j
  obtain ⟨a,b,p,ha⟩ := sep u hu
  have hz : A.run t a i = 0 := by_contra fun hh => e ⟨a,i,ha,hh⟩
  rw [← h.selected p, hz,zero_mul]

theorem Full.step (h : Full A B) {s t : T} (sep : Separates A B s) (X : Sq K)
    (hx : ∀ a : Form K V, a (A.tag s) = 0 → ∀ i, X * A.run t a i = 0)
    (a b : Form K V) (hb : b (B.tag s) = 0) (i j : Bit) :
    X * A.run t a i * B.run t b j = 0 := by
  rw [mul_assoc, h.recover, Finset.mul_sum]
  apply sum_eq_zero
  intro u _
  by_cases hu : u = s
  · rw [hu,hb,mul_zero,zero_smul,mul_zero]
  obtain ⟨x,y,p,hx'⟩ := sep u hu
  rw [← h.selected p,mul_smul_comm,← mul_assoc,hx x hx',zero_mul,smul_zero]

theorem Full.wide (h : Full A B) (t : T) {X Y : Sq K} (hx : X ≠ 0)
    (he : ∀ a b i j, X * A.run t a i * B.run t b j * Y = 0) : Y = 0 := by
  obtain ⟨i,r,hi⟩ : ∃ i r, X i r ≠ 0 := by
    by_contra! e
    exact hx (Matrix.ext e)
  ext s j
  have hh : X * (Matrix.single r s (1:K)) * Y = 0 := by
    obtain ⟨f,hm⟩ := h.generate t (Matrix.single r s 1)
    rw [hm, Finset.mul_sum, Finset.sum_mul]
    apply sum_eq_zero
    intro u _
    rw [mul_smul_comm,smul_mul_assoc,Select.atTag,← mul_assoc,he,smul_zero]
  have e := congrArg (fun M : Sq K => M i j) hh
  change (X * (Matrix.single r s (1:K)) * Y) i j = 0 at e
  rw [bridge] at e
  exact (mul_eq_zero.mp e).resolve_left hi

theorem march (ab : Full A B) (bc : Full B C) (cd : Full C D)
    {s t : T} (e1 : Separates B C s) (e2 : Separates C D s)
    {a : Form K V} (ha : High A s a) (act : Active A t a) (out : Outside D t s) :
    False := by
  obtain ⟨i,hi⟩ := act
  obtain ⟨d,l,hd,hl⟩ := out
  have h0 (b : Form K V) (hb : b (B.tag s) = 0) (j : Bit) :
      A.run t a i * B.run t b j = 0 := by
    apply ab.zero
    intro u
    rw [ha]
    split <;> simp_all
  apply hl
  apply bc.wide t hi
  intro b c j k
  exact cd.step e2 _ (fun x hx m => bc.step e1 _ h0 b x hx j m) c d hd k l

theorem High.tally {s : T} {a : Form K V} (h : High A s a)
    (b c d : Form K V) :
    tally A B C D a b c d = b (B.tag s) * c (C.tag s) * d (D.tag s) := by
  unfold Tapes.Cycle.tally
  unfold High at h
  simp_rw [h]
  simp

theorem highActive [IsAlgClosed K] (w : Works A B C D) (sb : Sound B) (sc : Sound C)
    (sd : Sound D) {s : T} {a : Form K V} (h : High A s a) (t : T) :
    ∃ u, u ≠ t ∧ Active A u a := by
  obtain ⟨b,hb⟩ := read_one (K:=K) (sb s)
  obtain ⟨c,hc⟩ := read_one (K:=K) (sc s)
  obtain ⟨d,hd⟩ := read_one (K:=K) (sd s)
  have hn : tally A B C D a b c d ≠ 0 := by rw [h.tally,hb,hc,hd]; simp
  by_contra! hh
  apply noOne w hn t
  intro u hu i j k l
  have hx : A.run u a i = 0 := by_contra fun e => hh u hu ⟨i,e⟩
  simp [loop,hx]

theorem lowActive [IsAlgClosed K] {A B C D : Site K V Tri}
    (w : Works A B C D) (sb : Sound B) (sc : Sound C) (sd : Sound D)
    {s : Tri} (hs : Repeat A s) {a : Form K V} (h : High A s a) (t : Tri) (ht : t ≠ s) :
    Active A t a := by
  obtain ⟨u,hu,i,hi⟩ := highActive w sb sc sd h s
  obtain ⟨z,hz⟩ := notApart (hs.2 u t hu ht)
  refine ⟨i,fun e => hi ?_⟩
  rw [Site.run,← hz,map_smul,LinearMap.smul_apply,Pi.smul_apply]
  exact (congrArg (z • ·) e).trans (smul_zero _)

end Tapes.Cycle
