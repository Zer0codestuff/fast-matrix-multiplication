module
public import Tapes.Scalar

/-! Saturated adjacent cuts. The inverse cut matrix reconstructs every local product. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset
open scoped Classical
variable {K V T : Type} [Field K] [AddCommGroup V] [Module K V]
variable {A B C D : Site K V T}

abbrev Ix (T : Type) := T × Bit × Bit
def Pick (A B : Site K V T) (s : T) (a b : Form K V) :=
  ∀ t, a (A.tag t) * b (B.tag t) = if s = t then 1 else 0
def Free (A B : Site K V T) := ∀ s, ∃ a b, Pick A B s a b

theorem Free.rev (h : Free A B) : Free B.rev A.rev := by
  intro s
  obtain ⟨a,b,h⟩ := h s
  exact ⟨b,a,fun t => (mul_comm _ _).trans (h t)⟩

structure Select (A B : Site K V T) where
  a : T → Form K V
  b : T → Form K V
  pick : ∀ s, Pick A B s (a s) (b s)

def Free.sel (h : Free A B) : Select A B where
  a s := (h s).choose
  b s := (h s).choose_spec.choose
  pick s := (h s).choose_spec.choose_spec

def Select.atTag (P : Select A B) (t : T) (s : Ix T) : Sq K :=
  A.run t (P.a s.1) s.2.1 * B.run t (P.b s.1) s.2.2
def Select.mat (P : Select A B) : Matrix (Ix T) (Ix T) K :=
  Matrix.of fun s t => P.atTag t.1 s t.2.1 t.2.2
def Select.dual (P : Select A B) : Matrix (Ix T) (Ix T) K :=
  Matrix.of fun t s => P.atTag t.1 s t.2.2 t.2.1

variable [Fintype T]
theorem Select.sum (h : Works A B C D) (Q : Select C D)
    (a b : Form K V) (i j : Bit) (s : Ix T) :
    ((fun t : Ix T => (A.run t.1 a i * B.run t.1 b j) t.2.1 t.2.2) ᵥ* Q.dual) s =
      pulse i j s.2.1 s.2.2 (a (A.tag s.1) * b (B.tag s.1)) := by
  have e := h a b (Q.a s.1) (Q.b s.1) i j s.2.1 s.2.2
  have w : tally A B C D a b (Q.a s.1) (Q.b s.1) = a (A.tag s.1) * b (B.tag s.1) := by
    unfold tally
    have eq := Q.pick s.1
    unfold Pick at eq
    simp only [mul_assoc (a _ * b _),eq]
    simp
  rw [w] at e
  simp_rw [loop_pair] at e
  simp only [vecMul, dotProduct, Fintype.sum_prod_type, Select.dual, of_apply, atTag]
  exact e

theorem Select.inverse (h : Works A B C D) (P : Select A B) (Q : Select C D) :
    P.mat * Q.dual = 1 := by
  ext s t
  change ((fun x : Ix T => (A.run x.1 (P.a s.1) s.2.1 *
    B.run x.1 (P.b s.1) s.2.2) x.2.1 x.2.2) ᵥ* Q.dual) t = _
  rw [Select.sum h, P.pick s.1, Matrix.one_apply]
  simp only [pulse, Prod.ext_iff]
  split_ifs <;> grind

theorem Select.recover (h : Works A B C D) (P : Select A B) (Q : Select C D)
    (t : T) (a b : Form K V) (i j : Bit) :
    A.run t a i * B.run t b j =
      ∑ s, (a (A.tag s) * b (B.tag s)) • P.atTag t (s,i,j) := by
  let v : Ix T → K := fun u => (A.run u.1 a i * B.run u.1 b j) u.2.1 u.2.2
  have hv : v ᵥ* Q.dual = fun s => pulse i j s.2.1 s.2.2 (a (A.tag s.1)*b (B.tag s.1)) :=
    funext (Select.sum h Q a b i j)
  have e : v ᵥ* Q.dual ᵥ* P.mat = v := by
    rw [vecMul_vecMul, mul_eq_one_comm.mp (Select.inverse h P Q), vecMul_one]
  rw [hv] at e
  ext x y
  have E := congrFun e (t,x,y)
  simp only [vecMul, dotProduct, Fintype.sum_prod_type, pulse, ite_mul, zero_mul,
    Select.mat, of_apply] at E
  rcases bit_cases i with rfl|rfl <;> rcases bit_cases j with rfl|rfl <;>
    simp at E <;> rw [Matrix.sum_apply] <;> exact E.symm

theorem Select.generate (h : Works A B C D) (P : Select A B) (Q : Select C D)
    (t : T) (M : Sq K) : ∃ f : Ix T → K, M = ∑ s, f s • P.atTag t s := by
  let v : Ix T → K := fun u => if t = u.1 then M u.2.1 u.2.2 else 0
  refine ⟨v ᵥ* Q.dual, ?_⟩
  have e : v = v ᵥ* Q.dual ᵥ* P.mat := by
    rw [vecMul_vecMul, mul_eq_one_comm.mp (Select.inverse h P Q), vecMul_one]
  ext i j
  have he := congrFun e (t,i,j)
  rw [show v (t,i,j) = M i j by simp [v]] at he
  rw [Matrix.sum_apply]
  exact he



def Full (A B : Site K V T) :=
  ∃ C D, Works A B C D ∧ Free A B ∧ Free C D

theorem Full.rev (h : Full A B) : Full B.rev A.rev := by
  obtain ⟨C,D,w,u,v⟩ := h
  exact ⟨D.rev,C.rev,w.rev.rot.rot,u.rev,v.rev⟩

theorem Full.free (h : Full A B) : Free A B := by
  obtain ⟨_,_,_,u,_⟩ := h
  exact u

theorem Full.recover (h : Full A B) (t : T) (a b : Form K V) (i j : Bit) :
    A.run t a i * B.run t b j =
      ∑ s, (a (A.tag s) * b (B.tag s)) • h.free.sel.atTag t (s,i,j) := by
  obtain ⟨C,D,w,_,v⟩ := h
  exact Select.recover w _ v.sel t a b i j

theorem Full.zero (h : Full A B) {a b : Form K V} (hab : ∀ t, a (A.tag t) * b (B.tag t) = 0)
    (t : T) (i j : Bit) : A.run t a i * B.run t b j = 0 := by
  rw [h.recover]
  simp [hab]

theorem Full.swap (h : Full A B) {a b a' b' : Form K V}
    (hab : ∀ t, a (A.tag t) * b (B.tag t) = a' (A.tag t) * b' (B.tag t))
    (t : T) (i j : Bit) : A.run t a i * B.run t b j = A.run t a' i * B.run t b' j := by
  rw [h.recover,h.recover t a' b']
  simp_rw [hab]

theorem Full.generate (h : Full A B) (t : T) (M : Sq K) :
    ∃ f : Ix T → K, M = ∑ s, f s • h.free.sel.atTag t s := by
  obtain ⟨C,D,w,_,v⟩ := h
  exact Select.generate w _ v.sel _ _

theorem Full.transport (h : Full A B) {t : T} (L R : Sq K)
    (he : ∀ (a b : Form K V) i j,
      L * (A.run t a i * B.run t b j) = (A.run t a i * B.run t b j) * R)
    (M : Sq K) : L * M = M * R := by
  obtain ⟨f,hm⟩ := h.generate t M
  rw [hm, Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun s _ => by rw [mul_smul_comm, smul_mul_assoc,Select.atTag,he]

theorem Full.plural [IsAlgClosed K] (h : Full A B) (t s : T)
    (hz : ∀ u, u ≠ s → ∀ i j, h.free.sel.atTag t (u,i,j) = 0) : False := by
  let P := h.free.sel
  obtain ⟨C,D,w,_,v⟩ := h
  let Q := v.sel
  let X : Matrix (Bit × Bit) (Bit × Bit) K :=
    Matrix.of fun i j => P.atTag t (s,i) j.1 j.2
  let Y : Matrix (Bit × Bit) (Bit × Bit) K :=
    Matrix.of fun j i => Q.atTag t (s,i) j.2 j.1
  have inv : Y * X = 1 := by
    ext i j
    have e := congrArg (fun M : Matrix (Ix T) (Ix T) K => M (t,i) (t,j))
      (mul_eq_one_comm.mp (Select.inverse w P Q))
    rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single s] at e
    · rw [Matrix.one_apply] at e
      simp only [Prod.mk.injEq, true_and] at e
      rw [Matrix.mul_apply,Matrix.one_apply]
      exact e
    · intro u _ hu
      refine sum_eq_zero fun z _ => ?_
      change _ * P.atTag t (u,z) j.1 j.2 = 0
      have hz' : P.atTag t (u,z) = 0 := hz u hu _ _
      rw [hz', Matrix.zero_apply,mul_zero]
    · simp
  have plain : Plain (A.run t (P.a s)) (B.run t (P.b s))
      (C.run t (Q.a s)) (D.run t (Q.b s)) 1 := by
    intro i j k l
    have e := congrArg (fun M : Matrix (Bit × Bit) (Bit × Bit) K => M (i,j) (k,l))
      (mul_eq_one_comm.mp inv)
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply] at e
    simp only [Prod.mk.injEq] at e
    rw [loop_pair]
    exact e
  exact noPlain one_ne_zero plain

end Tapes.Cycle
