module
public import Tapes.Halves

/-! Two opposite singleton projections jointly require eight dimensions. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset
open scoped Classical
variable {K V T : Type} [Field K] [AddCommGroup V] [Module K V]
variable {A B C D : Site K V T}

variable {A B C D : Site K V Tri} {s r u : Tri}

def Marked (A : Site K V Tri) (s : Tri) :=
  (∀ t, Named A t) ∨ ∃ u, u ≠ s ∧ Repeat A u

theorem Marked.off (h : Marked A s) (ha : Good A) : Off A s := by
  rcases h with E|⟨u,hu,R⟩
  · intro i j _ _ he
    exact (E j).solo ha.sound _ he
  exact R.off ha.sound hu

theorem Marked.rev (h : Marked A s) : Marked A.rev s := h

variable [IsAlgClosed K]

theorem Game.share (g : Game A B C D) (ab : Full A B) (ha : Repeat A s)
    (hb : Repeat B r) (hr : r ≠ s) {a : Form K V} (h : High A s a) (t : Tri) :
    ThinR (A.run t a) := by
  obtain ⟨b,k⟩ := hb.1
  have E (v : Tri) (hv : v ≠ r) : ThinR (A.run v a) := by
    obtain ⟨j,hj⟩ := g.rot.low hb k hv
    exact ab.clip h ⟨b,j,by rw [k,ite_eq_right hr],hj⟩
  by_cases e : t = r
  · obtain ⟨v,hv,vs⟩ := three hr
    subst t
    exact (E v hv).transfer (ha.2 _ _ hr vs)
  exact E t e

theorem Game.marked (g : Game A B C D) (ab : Full A B) (ha : Repeat A s)
    (hb : Marked B s) {a : Form K V} (h : High A s a) (t : Tri) :
    ThinR (A.run t a) := by
  rcases hb with E|⟨r,hr,hb⟩
  · apply ab.clip h
    apply Outside.undo
    apply ab.rev.outside
    intro u hu
    obtain ⟨b,k⟩ := E u
    obtain ⟨x,hx⟩ := read_one (K:=K) (g.a.sound u)
    refine ⟨b,x,fun v => ?_,by rw [Site.rev_tag,k,ite_eq_right hu]⟩
    rw [Site.rev_tag,Site.rev_tag,k]
    split <;> simp_all
  exact g.share ab ha hb hr h t

theorem Game.markedL (g : Game A B C D) (ab : Full A B) (hb : Repeat B s)
    (ha : Marked A s) {b : Form K V} (h : High B s b) (t : Tri) :
    ThinL (B.run t b) :=
  ThinR.flip (g.rev.rot.rot.marked ab.rev hb ha.rev h t)

theorem Game.opposite (g : Game A B C D) (ha : Repeat A s) (hc : Repeat C r)
    (hr : s ≠ r) (hd : Distinct D)
    (hb : Distinct B ∨ ∃ u, u ≠ s ∧ u ≠ r ∧ Repeat B u) : False := by
  have obs : Off B s ∧ Off B r := by
    rcases hb with e|⟨u,us,ur,e⟩
    · exact ⟨e.off _,e.off _⟩
    exact ⟨e.off g.b.sound us,e.off g.b.sound ur⟩
  have ab := markedFree ha.1 g.a.sound obs.1 g.b.sound
  have bc := (markedFree hc.1 g.c.sound obs.2 g.b.sound).flip
  have cd := hd.free g.c.sound g.c.many |>.flip
  have da := hd.free g.a.sound g.a.many
  have A1 := g.edge ab cd
  have B1 := g.rot.edge bc da
  have C1 := g.rot.rot.edge cd ab
  have D1 := g.rot.rot.rot.edge da bc
  obtain ⟨a,hs⟩ := ha.1
  obtain ⟨c,ht⟩ := hc.1
  have th (t : Tri) : ThinR (A.run t a) ∧ ThinL (C.run t c) := by
    rcases hb with e|⟨u,us,ur,e⟩
    · exact ⟨A1.clip hs (B1.outside t (separate (e.solo s) (hc.off g.c.sound hr.symm))),
        B1.clipL ht (A1.rev.outside t
          (separate (A:=B.rev) (B:=A.rev) (e.solo r) (ha.off g.a.sound hr))).undo⟩
    exact ⟨g.share A1 ha e us hs t,
      g.rot.markedL B1 hc (Or.inr ⟨u,ur,e⟩) ht t⟩
  obtain ⟨ds,ds1,ds0⟩ := (hd s r hr).read
  obtain ⟨dr,dr1,dr0⟩ := (hd r s hr.symm).read
  obtain ⟨bs,bs1⟩ := read_one (K:=K) (g.b.sound s)
  obtain ⟨br,br1⟩ := read_one (K:=K) (g.b.sound r)
  obtain ⟨cs,cs1⟩ := read_one (K:=K) (g.c.sound s)
  obtain ⟨ar,ar1⟩ := read_one (K:=K) (g.a.sound r)
  have hn : tally D A B C ds a bs cs ≠ 0 := by
    rw [← tally_rot,hs.tally,bs1,cs1,ds1]; simp
  have hm : tally C D A B c dr ar br ≠ 0 := by
    rw [ht.tally,dr1,ar1,br1]; simp
  let L := fun t => cost (D.run t ds) (A.run t a) (B.run t bs) (C.run t cs)
  let R := fun t => cost (C.run t c) (D.run t dr) (A.run t ar) (B.run t br)
  have quota (t : Tri) : L t + R t ≤ 2 := by
    obtain ⟨X,Y⟩ := th t
    by_cases h : Active A t a
    · by_cases k : Active C t c
      · exact Nat.add_le_add (cost_both (C1.force ht k ds0) X) (cost_both Y (D1.forceR hs h dr0))
      have z : R t = 0 := cost_zero_left (fun i => by_contra fun e => k ⟨i,e⟩)
      rw [z,add_zero]
      exact cost_right X
    have z : L t = 0 := cost_zero_right (fun i => by_contra fun e => h ⟨i,e⟩)
    rw [z,zero_add]
    exact cost_left Y
  have total : 4+4 ≤ ∑ t, (L t + R t) := by
    rw [sum_add_distrib]
    exact Nat.add_le_add (need g.rot.rot.rot.play hn) (need g.rot.rot.play hm)
  have bad := total.trans (sum_le_sum (fun t _ => quota t))
  simp at bad

end Tapes.Cycle
