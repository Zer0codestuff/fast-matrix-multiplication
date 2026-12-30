module
public import Tapes.Shear

/-! Eliminating a repeated singleton on adjacent or opposite vertices. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset
open scoped Classical
variable {K V T : Type} [Field K] [AddCommGroup V] [Module K V]
variable {A B C D : Site K V T}

variable {A B C D : Site K V Tri} {s : Tri}

theorem prepare (ha : Repeat A s) (hb : Repeat B s) (gc : Good C) (D : Site K V Tri) :
    ∃ x y z p : Tri → V,
      Repeat (A.withTags x) 0 ∧ Repeat (B.withTags y) 0 ∧
      Aligned K (z 0) (z 1) (z 2) ∧ Aligned K (p 0) (p 1) (p 2) ∧
      ∀ a b c d,
        tally (A.withTags x) (B.withTags y) (C.withTags z) (D.withTags p) a b c d =
        tally A B C D a b c d := by
  obtain ⟨j,hj,hs⟩ := gc.other s
  obtain ⟨i,hi,hij⟩ := three hj.symm
  obtain ⟨u,hu⟩ := notApart (ha.2 _ _ hj hi)
  obtain ⟨v,hv⟩ := notApart (hb.2 _ _ hj hi)
  obtain ⟨r,hr⟩ := align _ (C.tag i) _ hs
  let Y := C.tag i + r • C.tag j
  let Z := (u*v) • D.tag j - r • D.tag i
  obtain ⟨q,hq⟩ := alignOther K (D.tag s) (D.tag i) Z
  refine ⟨![A.tag s,A.tag i,A.tag i],![B.tag s,B.tag i,B.tag i],
    ![C.tag s,Y,C.tag j - q • Y],![D.tag s,D.tag i + q • Z,Z],
    repeatedPair _ ha hi.symm,repeatedPair _ hb hi.symm,hr q,hq,?_⟩
  intro a b c d
  unfold tally
  rw [Fin.sum_univ_three, sum3 _ hi.symm hj.symm hij]
  simp [Y,Z,←hu,←hv]
  ring

theorem quotaThree {L : Tri → ℕ} (h : 4 ≤ ∑ t, L t) (u : ∀ t, L t ≤ 1) : False := by
  have hh := h.trans (sum_le_sum (s:=univ) (fun t _ => u t))
  simp at hh

variable [FiniteDimensional K V] [IsAlgClosed K]

theorem Game.doubleAdjacent (g : Game A B C D) (ha : Repeat A s) (hb : Repeat B s) :
    False := by
  obtain ⟨x,y,z,p,hx,hy,hz,hp,e⟩ := prepare ha hb g.c D
  have G := g.change x y z p e
  rcases G.c.aligned hz with H|H
  case inr => exact G.triple hx hy H
  rcases G.d.aligned hp with J|J
  case inr => exact G.rot.rot.rot.triple J hx hy
  have bc := markedFree hy.1 G.b.sound (H.off G.c) G.c.sound
  have da := (markedFree hx.1 G.a.sound (J.off G.d) G.d.sound).flip
  obtain ⟨a,fa⟩ := hx.1
  obtain ⟨b,fb⟩ := hy.1
  obtain ⟨c,fc⟩ := read_one (K:=K) (G.c.sound 0)
  obtain ⟨d,fd⟩ := read_one (K:=K) (G.d.sound 0)
  have hn : tally (A.withTags x) (B.withTags y) (C.withTags z) (D.withTags p) a b c d ≠ 0 := by
    rw [fa.tally,fb 0,fc,fd]
    simp
  apply quotaThree (need G.play hn)
  intro t
  exact cost_both (G.rot.rot.rot.markedL (G.rot.rot.rot.edge da bc) hx J fa t)
    (G.rot.marked (G.rot.edge bc da) hy H fb t)

theorem Game.doubleOpposite (g : Game A B C D) (ha : Repeat A s) (hc : Repeat C s) :
    False := by
  obtain ⟨x,z,y,p,hx,hz,hy,hp,e⟩ := prepare ha hc g.b D
  have G := g.change x y z p (by
    intro a b c d
    have hh := e a c b d
    unfold tally at *
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hh)
  rcases G.b.aligned hy with H|H
  case inr => exact G.triple hx H hz
  rcases G.d.aligned hp with J|J
  case inr => exact G.rot.rot.triple hz J hx
  have bc := (markedFree hz.1 G.c.sound (H.off G.b) G.b.sound).flip
  have da := (markedFree hx.1 G.a.sound (J.off G.d) G.d.sound).flip
  obtain ⟨a,fa⟩ := hx.1
  obtain ⟨c,fc⟩ := hz.1
  obtain ⟨b,fb⟩ := read_one (K:=K) (G.b.sound 0)
  obtain ⟨d,fd⟩ := read_one (K:=K) (G.d.sound 0)
  have hn : tally (A.withTags x) (B.withTags y) (C.withTags z) (D.withTags p) a b c d ≠ 0 := by
    rw [fa.tally,fc 0,fb,fd]
    simp
  apply quotaThree (need G.play hn)
  intro t
  exact cost_opposite (G.rot.rot.rot.markedL (G.rot.rot.rot.edge da bc) hx J fa t)
    (G.rot.markedL (G.rot.edge bc da) hz H fc t)

end Tapes.Cycle
