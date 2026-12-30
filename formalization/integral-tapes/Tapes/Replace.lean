module
public import Tapes.Opposite

/-! A change of product presentation preserves the full local return law. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset
open scoped Classical
variable {K V T : Type} [Field K] [AddCommGroup V] [Module K V]
variable {A B C D : Site K V T}

def Site.withTags (A : Site K V T) {U : Type} (x : U → V) : Site K V U :=
  ⟨x,A.op⟩

@[simp] theorem Site.withTags_tag {U : Type} (x : U → V) :
    (A.withTags x).tag = x := rfl
@[simp] theorem Site.withTags_get {U : Type} (x : U → V) (i j k : Bit) :
    (A.withTags x).get i j k = A.get i j k := rfl

theorem rawTally [Fintype T] (A B C D : Site K V T) (a b c d : Form K V) (i j k l : Bit) :
    ∑ t, loop (A.run t a i) (B.run t b j) (C.run t c k) (D.run t d l) =
    ∑ r, ∑ u, ∑ v, ∑ w, tally A B C D (A.get i r u a) (B.get j u v b)
      (C.get k v w c) (D.get l w r d) := by
  simp_rw [loop_four]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  rfl

theorem replaceTags {U : Type} [Fintype T] [Fintype U]
    (w : Works A B C D) (n : Live A B C D) (x y z p : U → V)
    (e : ∀ a b c d, tally (A.withTags x) (B.withTags y) (C.withTags z) (D.withTags p) a b c d =
      tally A B C D a b c d) :
    Works (A.withTags x) (B.withTags y) (C.withTags z) (D.withTags p) ∧
    Live (A.withTags x) (B.withTags y) (C.withTags z) (D.withTags p) := by
  constructor
  · intro a b c d i j k l
    rw [rawTally]
    simp only [Site.withTags_get,e]
    rw [← rawTally,w a b c d i j k l]
  obtain ⟨a,b,c,d,hn⟩ := n
  exact ⟨a,b,c,d,by rwa [e]⟩

theorem sum3 {U : Type} [AddCommMonoid U] (f : Tri → U) {s i j : Tri} (si : s ≠ i)
    (sj : s ≠ j) (ij : i ≠ j) : ∑ t, f t = f s + f i + f j := by
  rw [Fin.sum_univ_three]
  rcases tri_cases s with rfl|rfl|rfl <;> rcases tri_cases i with rfl|rfl|rfl <;>
    rcases tri_cases j with rfl|rfl|rfl <;> first | contradiction | ac_rfl

section
variable [FiniteDimensional K V] [IsAlgClosed K] {A B C D : Site K V Tri}
theorem safe (w : Works A B C D) (n : Live A B C D) : Good A := by
  refine ⟨?_,noScalar w.rot n.rot⟩
  intro s h
  obtain ⟨i,j,hi,hj,hij⟩ : ∃ i j : Tri, s ≠ i ∧ s ≠ j ∧ i ≠ j :=
    (by decide : ∀ s : Tri, ∃ i j : Tri, s ≠ i ∧ s ≠ j ∧ i ≠ j) s
  let f : Bit → Tri := ![i,j]
  have e := replaceTags w n (A.tag ∘ f) (B.tag ∘ f) (C.tag ∘ f) (D.tag ∘ f) (by
    intro a b c d
    unfold tally
    rw [Fin.sum_univ_two,sum3 _ hi hj hij]
    simp [f,h])
  exact noPair e.1 e.2

theorem game (w : Works A B C D) (n : Live A B C D) : Game A B C D :=
  ⟨w,n,safe w n,safe w.rot n.rot,safe w.rot.rot n.rot.rot,
    safe w.rot.rot.rot n.rot.rot.rot⟩

theorem Game.change (g : Game A B C D) (x y z p : Tri → V)
    (e : ∀ a b c d, tally (A.withTags x) (B.withTags y) (C.withTags z) (D.withTags p) a b c d =
      tally A B C D a b c d) :
    Game (A.withTags x) (B.withTags y) (C.withTags z) (D.withTags p) :=
  (replaceTags g.play g.live x y z p e).elim game

theorem Game.triple (g : Game A B C D) {s : Tri} (ha : Repeat A s) (hb : Repeat B s)
    (hc : Repeat C s) : False := by
  obtain ⟨i,j,hi,hj,hij⟩ : ∃ i j : Tri, s ≠ i ∧ s ≠ j ∧ i ≠ j :=
    (by decide : ∀ s : Tri, ∃ i j : Tri, s ≠ i ∧ s ≠ j ∧ i ≠ j) s
  obtain ⟨x,hx⟩ := notApart (ha.2 _ _ hj.symm hi.symm)
  obtain ⟨y,hy⟩ := notApart (hb.2 _ _ hj.symm hi.symm)
  obtain ⟨z,hz⟩ := notApart (hc.2 _ _ hj.symm hi.symm)
  let f : Bit → Tri := ![s,i]
  have e := replaceTags g.play g.live (A.tag ∘ f) (B.tag ∘ f) (C.tag ∘ f)
    ![D.tag s,D.tag i + (x*y*z) • D.tag j] (by
      intro a b c d
      unfold tally
      rw [Fin.sum_univ_two,sum3 _ hi hj hij]
      simp [f,← hx,← hy,← hz]
      ring)
  exact noPair e.1 e.2

end
end Tapes.Cycle
