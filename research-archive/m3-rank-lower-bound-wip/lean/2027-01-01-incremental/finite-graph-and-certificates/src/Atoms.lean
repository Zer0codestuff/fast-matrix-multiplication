import Profiles
namespace M3Graph
namespace Signal
def axisOne (o : Ops α) (s : Counts) (e : EdgeVal α) (k d : Nat) : α :=
    o.and (o.all (vertices s k) fun i => o.le 2 (vertices s d) (miss o e k i d))
      (o.and (o.all (slots s) fun x => o.implies (live o s e x) (slotAnnOK o s e x.1 k d))
        (o.and (o.all (vertices s d) fun j => o.le 8 (slots s) fun x =>
          o.and (live o s e x) (ann o s e x.1 k d j))
          (o.all (choose2 (vertices s d)) fun ij => o.le 3 (slots s) fun x =>
            o.and (live o s e x) (annPair o s e x.1 k d ij))))
theorem axisOK_as_one (o : Ops α) (s : Counts) (e : EdgeVal α) :
    axisOK o s e = o.all orient (fun kd => axisOne o s e kd.1 kd.2) := rfl

theorem map_axisOne {o : Ops α} {q : Ops γ} {f : α → γ}
    (h : Ops.Hom o q f) (s : Counts) (e : EdgeVal α) (k d : Nat) :
    f (axisOne o s e k d) = axisOne q s (fun a i b j => f (e a i b j)) k d := by
  simp only [axisOne,h.and,h.map_all,h.map_le,h.map_implies,Function.comp_def,
    map_miss h,map_live h,map_slotAnnOK h,map_ann h,map_annPair h]

end Signal

inductive Atom where
  | shape | axis (k d : Nat) | plane (a c j : Nat)
  | double8 (a c j k : Nat)
  | matchOK | forced | outer | excess | outer333 | rect333
  deriving DecidableEq,Repr
inductive ProfileKind where
  | high | low | cubic
  deriving DecidableEq,Repr

namespace Atom
open Signal
def value (o : Ops α) (s : Counts) (e : EdgeVal α) : Atom → α
  | .shape => Signal.shape o s e
  | .axis k d => axisOne o s e k d
  | .plane a c j => o.neg (planeBadAt o s e a c j)
  | .double8 a c j k => o.neg (o.and (forcedEight o s e a c j) (forcedEight o s e a c k))
  | .matchOK => Signal.matchOK o s e
  | .forced => forcedEdge o s e
  | .outer => outerOK o s e
  | .excess => excessOK o s e
  | .outer333 => outerForced333 o s e
  | .rect333 => Signal.rect333 o s e

def valid (s : Counts) (p : ProfileKind) : Atom → Prop
  | .shape => True
  | .axis k d => (k,d)∈orient
  | .plane a c j => (a,c)∈orient ∧ j∈vertices s c
  | .double8 a c j k => (a,c)∈orient ∧ s.size a=2 ∧ (j,k)∈choose2 (vertices s c)
  | .matchOK => p≠.high
  | .forced | .outer | .excess => p=.low
  | .outer333 | .rect333 => p=.cubic

instance (s : Counts) (p : ProfileKind) (a : Atom) : Decidable (valid s p a) :=
  by cases a <;> unfold valid <;> infer_instance

theorem map_value {o : Ops α} {q : Ops γ} {f : α → γ}
    (h : Ops.Hom o q f) (s : Counts) (e : EdgeVal α) (a : Atom) :
    f (value o s e a) = value q s (fun a i b j => f (e a i b j)) a := by
  cases a <;> simp only [value,map_shape h,map_axisOne h,h.neg,h.and,map_planeBadAt h,
    map_forcedEight h,map_matchOK o s e h,map_forcedEdge o s e h,map_outerOK o s e h,
    map_excessOK o s e h,map_outerForced333 o s e h,map_rect333 o s e h]

structure Holds (s : Counts) (e : EdgeVal Bool) (p : ProfileKind) : Prop where
  shape_ok : Signal.shape Ops.bool s e=true
  axis_ok : axisOK Ops.bool s e=true
  plane_ok : planeBad Ops.bool s e=false
  matching : p≠.high → Signal.matchOK Ops.bool s e=true
  forced_ok : p=.low → forcedEdge Ops.bool s e=true
  outer_ok : p=.low → outerOK Ops.bool s e=true
  excess_ok : p=.low → excessOK Ops.bool s e=true
  outer333_ok : p=.cubic → outerForced333 Ops.bool s e=true
  rect333_ok : p=.cubic → Signal.rect333 Ops.bool s e=true

theorem holds_from_accept (s : Counts) (e : EdgeVal Bool) :
    accept Ops.bool s e=true →
    Signal.shape Ops.bool s e=true ∧ axisOK Ops.bool s e=true ∧ planeBad Ops.bool s e=false := by
  intro h
  change (Signal.shape Ops.bool s e && (axisOK Ops.bool s e && !planeBad Ops.bool s e))=true at h
  simpa using h

theorem Holds.high (s : Counts) (e : EdgeVal Bool) (h : accept Ops.bool s e=true) :
    Holds s e .high := by
  obtain ⟨hs,ha,hp⟩ := holds_from_accept s e h
  exact ⟨hs,ha,hp,by simp,by simp,by simp,by simp,by simp,by simp⟩

theorem Holds.low (s : Counts) (e : EdgeVal Bool) (h : lowAccept Ops.bool s e=true) :
    Holds s e .low := by
  change (Signal.matchOK Ops.bool s e &&
    (accept Ops.bool s e && (forcedEdge Ops.bool s e &&
    (outerOK Ops.bool s e && excessOK Ops.bool s e))))=true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hs,ha,hp⟩ := holds_from_accept s e h.2.1
  exact ⟨hs,ha,hp,fun _=>h.1,fun _=>h.2.2.1,
    fun _=>h.2.2.2.1,fun _=>h.2.2.2.2,by simp,by simp⟩

theorem Holds.cubic (s : Counts) (e : EdgeVal Bool) (h : accept333 Ops.bool s e=true) :
    Holds s e .cubic := by
  change (Signal.matchOK Ops.bool s e &&
    (accept Ops.bool s e && (outerForced333 Ops.bool s e && Signal.rect333 Ops.bool s e)))=true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hs,ha,hp⟩ := holds_from_accept s e h.2.1
  exact ⟨hs,ha,hp,fun _=>h.1,by simp,by simp,by simp,fun _=>h.2.2.1,fun _=>h.2.2.2⟩

theorem necessary {s : Counts} {e : EdgeVal Bool} {p : ProfileKind}
    (h : Holds s e p) (a : Atom) (ha : a.valid s p) : a.value Ops.bool s e=true := by
  cases a with
  | shape => exact h.shape_ok
  | axis k d =>
    have hh := h.axis_ok
    rw [axisOK_as_one,Ops.all_bool] at hh
    exact List.all_eq_true.mp hh (k,d) ha
  | plane a c j =>
    have hh := h.plane_ok
    change (Ops.bool.any orient (fun ac =>
        Ops.bool.any (vertices s ac.2) (fun j=>planeBadAt Ops.bool s e ac.1 ac.2 j)) ||
        _)=false at hh
    simp only [Bool.or_eq_false_iff] at hh
    have h1 := hh.1
    rw [Ops.any_bool] at h1
    have h2 := List.any_eq_false.mp h1 (a,c) ha.1
    rw [Ops.any_bool] at h2
    have h2f : (vertices s c).any (fun j => planeBadAt Ops.bool s e a c j)=false := by simpa using h2
    have h3 := List.any_eq_false.mp h2f j ha.2
    change (!planeBadAt Ops.bool s e a c j)=true
    simp [h3]
  | double8 a c j k =>
    have hh := h.plane_ok
    change (_ || Ops.bool.any orient (fun ac => if s.size ac.1=2 then
      Ops.bool.any (choose2 (vertices s ac.2)) (fun jk =>
        Ops.bool.and (forcedEight Ops.bool s e ac.1 ac.2 jk.1)
          (forcedEight Ops.bool s e ac.1 ac.2 jk.2))
      else Ops.bool.ff))=false at hh
    simp only [Bool.or_eq_false_iff] at hh
    have h1 := hh.2
    rw [Ops.any_bool] at h1
    have h2 := List.any_eq_false.mp h1 (a,c) ha.1
    have h2' : Ops.bool.any (choose2 (vertices s c)) (fun jk =>
      Ops.bool.and (forcedEight Ops.bool s e a c jk.1) (forcedEight Ops.bool s e a c jk.2))=false := by
      simpa [ha.2.1] using h2
    rw [Ops.any_bool] at h2'
    have h3 := List.any_eq_false.mp h2' (j,k) ha.2.2
    change (!(forcedEight Ops.bool s e a c j && forcedEight Ops.bool s e a c k))=true
    change ¬ ((forcedEight Ops.bool s e a c j && forcedEight Ops.bool s e a c k)=true) at h3
    cases hx : forcedEight Ops.bool s e a c j <;> cases hy : forcedEight Ops.bool s e a c k <;> simp_all
  | matchOK => exact h.matching ha
  | forced => exact h.forced_ok ha
  | outer => exact h.outer_ok ha
  | excess => exact h.excess_ok ha
  | outer333 => exact h.outer333_ok ha
  | rect333 => exact h.rect333_ok ha

end Atom

def atomWord (s : Counts) (ab : Nat) (a : Atom) : Nat :=
  let o := Ops.packed (2^suffixBits s)
  a.value o s (edgeVal o s (sliceInput s ab))

theorem atomWord_bit (s : Counts) (ab i : Nat) (hi : i<2^suffixBits s) (a : Atom) :
    (atomWord s ab a).testBit i =
      a.value Ops.bool s (edgeVal Ops.bool s ((2^suffixBits s*ab+i).testBit)) := by
  unfold atomWord
  rw [Atom.map_value (Ops.packedHom _ _ hi)]
  congr 1
  funext x j y k
  unfold edgeVal
  cases edgeIndex s x j y k <;> simp [Ops.packed,Ops.bool,sliceInput_bit _ _ _ _ hi]

def atomList (s : Counts) (p : ProfileKind) : List Atom :=
  [.shape] ++ orient.map (fun ac => .axis ac.1 ac.2) ++
  (orient.flatMap fun ac => (vertices s ac.2).map fun j => .plane ac.1 ac.2 j) ++
  (orient.flatMap fun ac => if s.size ac.1=2 then
    (choose2 (vertices s ac.2)).map fun jk => .double8 ac.1 ac.2 jk.1 jk.2 else []) ++
  (match p with | .high => [] | .low => [.matchOK,.forced,.outer,.excess] | .cubic => [.matchOK,.outer333,.rect333])

def andMasks (N : Nat) (vs : List Nat) : Nat :=
  vs.foldr (· &&& ·) (BExp.full N)

theorem andMasks_bit (N : Nat) (vs : List Nat) (i : Nat) (hi : i<N) :
    (andMasks N vs).testBit i = vs.all (fun v=>v.testBit i) := by
  induction vs with
  | nil => simp [andMasks,BExp.full,hi]
  | cons v vs ih =>
    change (v &&& andMasks N vs).testBit i = (v.testBit i && vs.all (fun v=>v.testBit i))
    simp [ih]

/-- A certificate contains exact, independently kernel-checked atomic bit masks.
A selected subfamily suffices; there is no trust in a heuristic that chooses it. -/
structure AtomWitness (s : Counts) (ab : Nat) (p : ProfileKind) where
  atom : Atom
  value : Nat
  valid : atom.valid s p
  exactWord : atomWord s ab atom=value

theorem atom_certificate (s : Counts) (ab : Nat) (p : ProfileKind)
    (W : List (AtomWitness s ab p)) (ks : List Nat)
    (hc : andMasks (2^suffixBits s) (W.map AtomWitness.value) &&&
      (BExp.full (2^suffixBits s) ^^^ keyMask (sliceKeys s ab ks)) = 0)
    (g : Graph) (hb : g.bounded s=true) (hab : g.ab=ab)
    (ha : Atom.Holds s (edgeVal Ops.bool s (g.key s).testBit) p) : g.key s∈ks := by
  obtain ⟨i,hi,he⟩ := key_split s g hb
  rw [hab] at he
  have hw : (andMasks (2^suffixBits s) (W.map AtomWitness.value)).testBit i=true := by
    rw [andMasks_bit _ _ i hi]
    apply List.all_eq_true.mpr
    intro v hv
    rcases List.mem_map.mp hv with ⟨w,hw,hv⟩
    rw [← hv,← w.exactWord,atomWord_bit s ab i hi w.atom,← he]
    exact Atom.necessary ha w.atom w.valid
  have hh := congrArg (fun n : Nat => n.testBit i) hc
  simp [hw,BExp.full,hi,keyMask_bit] at hh
  rw [he]
  exact sliceKeys_mem _ _ _ _ hh

end M3Graph
