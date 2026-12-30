module
public import Tapes.Propagation

/-! Two terms, a single collision and adjacent collisions with different singleton labels. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset
open scoped Classical
variable {K V T : Type} [Field K] [AddCommGroup V] [Module K V]
variable {A B C D : Site K V T}

theorem twin (u v t : Bit) (h : u ≠ v) : t = u ∨ t = v := by
  revert u v t; decide

theorem Outside.undo {s t : T} (h : Outside A.rev t s) : Outside A t s := by
  obtain ⟨a,i,ha,hi⟩ := h
  exact ⟨a,i,ha,fun e => hi (by simp [e])⟩

theorem pairDistinct {A : Site K V Bit} (h : ¬ Scalar A) : Distinct A := by
  intro u v huv ha
  apply h
  refine ⟨A.tag v,fun t => ?_⟩
  rcases twin u v t huv with rfl|rfl
  · exact Submodule.mem_span_singleton.mp ha
  · exact ⟨1,one_smul _ _⟩

theorem pairSound {A : Site K V Bit} (h : Distinct A) : Sound A := by
  intro u hu
  obtain ⟨v,hv⟩ : ∃ v, u ≠ v := (by decide : ∀ i : Bit, ∃ j, i ≠ j) u
  exact h u v hv (by simp [hu])

theorem pairNamed {A : Site K V Bit} (h : Distinct A) (s : Bit) : Named A s := by
  obtain ⟨u,hu⟩ : ∃ u, s ≠ u := by decide +revert
  obtain ⟨a,hs,hee⟩ := (h s u hu).read
  refine ⟨a,fun t => ?_⟩
  rcases twin s u t hu with rfl|rfl <;> simp_all

theorem pairFree {A B : Site K V Bit} (h : Distinct A) (hb : Sound B) : Free A B := by
  intro u
  obtain ⟨a,ha⟩ := pairNamed h u
  obtain ⟨b,hb⟩ := read_one (K:=K) (hb u)
  refine ⟨a,b,fun t => ?_⟩
  rw [ha]
  split <;> simp_all

theorem noPair [FiniteDimensional K V] [IsAlgClosed K] {A B C D : Site K V Bit}
    (h : Works A B C D) (n : Live A B C D) : False := by
  have da := pairDistinct (noScalar h.rot n.rot)
  have db := pairDistinct (noScalar h.rot.rot n.rot.rot)
  have dc := pairDistinct (noScalar h.rot.rot.rot n.rot.rot.rot)
  have dd := pairDistinct (noScalar h n)
  have ab : Full A B := ⟨C,D,h,pairFree da (pairSound db),pairFree dc (pairSound dd)⟩
  have bc : Full B C := ⟨D,A,h.rot,pairFree db (pairSound dc),pairFree dd (pairSound da)⟩
  have cd : Full C D := ⟨A,B,h.rot.rot,pairFree dc (pairSound dd),pairFree da (pairSound db)⟩
  obtain ⟨a,ha⟩ := pairNamed da 0
  obtain ⟨t,_,ht⟩ := highActive h (pairSound db) (pairSound dc) (pairSound dd) ha 0
  exact march ab bc cd (separate₂ (db.solo _) (pairSound dc))
    (separate₂ (dc.solo _) (pairSound dd)) ha ht
    (cd.rev.outside t (separate₂ (A:=D.rev) (B:=C.rev) (dd.solo 0) (pairSound dc))).undo

structure Good (A : Site K V Tri) : Prop where
  sound : Sound A
  many : ¬Scalar A

structure Game (A B C D : Site K V Tri) : Prop where
  play : Works A B C D
  live : Live A B C D
  a : Good A
  b : Good B
  c : Good C
  d : Good D

variable {A B C D : Site K V Tri}
theorem Good.rev (g : Good A) : Good A.rev := ⟨g.sound,g.many⟩
theorem Game.rot (g : Game A B C D) : Game B C D A := ⟨g.play.rot,g.live.rot,g.b,g.c,g.d,g.a⟩
theorem Game.rev (g : Game A B C D) : Game D.rev C.rev B.rev A.rev :=
  ⟨g.play.rev,g.live.rev,g.d.rev,g.c.rev,g.b.rev,g.a.rev⟩

theorem Game.edge (g : Game A B C D) (f : Free A B) (e : Free C D) : Full A B :=
  ⟨C,D,g.play,f,e⟩

theorem Game.low [IsAlgClosed K] (g : Game A B C D) {s t : Tri} (h : Repeat A s)
    {a : Form K V} (ha : High A s a) (ht : t ≠ s) : Active A t a :=
  lowActive g.play g.b.sound g.c.sound g.d.sound h ha t ht

theorem Game.single [IsAlgClosed K] (g : Game A B C D) {s : Tri} (ha : Repeat A s)
    (db : Distinct B) (dc : Distinct C) (dd : Distinct D) : False := by
  have ab := (db.free g.a.sound g.a.many).flip
  have cd := dc.free g.d.sound g.d.many
  have bc := db.free g.c.sound g.c.many
  have da := dd.free g.a.sound g.a.many
  obtain ⟨a,h⟩ := ha.1
  obtain ⟨u,_,act⟩ := highActive g.play g.b.sound g.c.sound g.d.sound h s
  exact march (g.edge ab cd) (g.rot.edge bc da) (g.rot.rot.edge cd ab)
    (separate (db.solo _) (dc.off _)) (separate (dc.solo _) (dd.off _)) h act
    ((g.rot.rot.edge cd ab).rev.outside u
      (separate (A:=D.rev) (B:=C.rev) (dd.solo s) (dc.off s))).undo

theorem Game.adjacent [IsAlgClosed K] (g : Game A B C D) {s r : Tri}
    (ha : Repeat A s) (db : Distinct B) (dc : Distinct C) (hd : Repeat D r) (hs : s ≠ r) :
    False := by
  have ab := (db.free g.a.sound g.a.many).flip
  have cd := dc.free g.d.sound g.d.many
  have bc := db.free g.c.sound g.c.many
  have da := markedFree hd.1 g.d.sound (ha.off g.a.sound hs) g.a.sound
  obtain ⟨a,h⟩ := ha.1
  obtain ⟨d,k⟩ := hd.1
  obtain ⟨u,us,ur⟩ := three hs
  obtain ⟨l,hl⟩ := g.rot.rot.rot.low hd k ur
  exact march (g.edge ab cd) (g.rot.edge bc da) (g.rot.rot.edge cd ab)
    (separate (db.solo _) (dc.off _)) (separate (dc.solo _) (hd.off g.d.sound hs.symm))
    h (g.low ha h us) ⟨d,l,by rw [k, ite_eq_right hs.symm],hl⟩

end Tapes.Cycle
