module
public import Tapes.Return
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

/-! Local charts on the binary cycle. The two matrix indices are the
incoming and outgoing edge. The covector reads the returned register. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset
open scoped Classical
abbrev Bit := Fin 2
abbrev Sq (K : Type) := Matrix Bit Bit K
abbrev Row (K : Type) := Bit → K
abbrev Form (K V : Type) [Field K] [AddCommGroup V] [Module K V] := Module.Dual K V
variable {K V T : Type} [Field K] [AddCommGroup V] [Module K V]

structure Site (K V T : Type) [Field K] [AddCommGroup V] [Module K V] where
  tag : T → V
  op : V →ₗ[K] Form K V →ₗ[K] (Bit → Sq K)

variable (A B C D : Site K V T)
def Site.run (S : Site K V T) (t : T) (a : Form K V) (i : Bit) : Sq K :=
  S.op (S.tag t) a i

def pulse (i j k l : Bit) (x : K) := if i = k ∧ j = l then x else 0
def loop (a b c d : Sq K) : K := (a * b * c * d).trace
theorem loop_rot (a b c d : Sq K) : loop b c d a = loop a b c d := by
  unfold loop
  rw [trace_mul_comm _ a, ← mul_assoc, ← mul_assoc]

theorem loop_rev (a b c d : Sq K) : loop dᵀ cᵀ bᵀ aᵀ = loop a b c d := by
  simp only [loop, ← transpose_mul, trace_transpose, mul_assoc]

theorem loop_pair (a b c d : Sq K) : loop a b c d = ∑ i, ∑ j, (a*b) i j * (c*d) j i := by
  rw [loop, mul_assoc (a*b), trace]
  exact sum_congr rfl fun i _ => Matrix.mul_apply

theorem loop_wire (a b c : Sq K) (p q : Row K) :
    loop a b c (vecMulVec p q) = ((q ᵥ* a) ᵥ* b) ⬝ᵥ (c *ᵥ p) := by
  rw [loop, mul_vecMulVec, trace_vecMulVec, dotProduct_comm,
    dotProduct_mulVec, ← vecMul_vecMul, ← vecMul_vecMul, dotProduct_mulVec]

theorem loop_four (a b c d : Sq K) :
    loop a b c d = ∑ i, ∑ j, ∑ k, ∑ l, a i j * b j k * c k l * d l i := by
  rw [loop_pair]
  apply sum_congr rfl
  intro i _
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  ring

def tally [Fintype T] (a b c d : Form K V) : K :=
  ∑ t, a (A.tag t) * b (B.tag t) * c (C.tag t) * d (D.tag t)

def Works [Fintype T] : Prop :=
  ∀ (a b c d : Form K V) (i j k l : Bit),
    ∑ t, loop (A.run t a i) (B.run t b j) (C.run t c k) (D.run t d l) =
      pulse i j k l (tally A B C D a b c d)

def Live [Fintype T] : Prop := ∃ a b c d, tally A B C D a b c d ≠ 0

def Site.rev (S : Site K V T) : Site K V T where
  tag := S.tag
  op := {
    toFun x := {
      toFun a i := (S.op x a i)ᵀ
      map_add' a b := by ext; simp
      map_smul' c a := by ext; simp }
    map_add' x y := by ext; simp
    map_smul' c x := by ext; simp }

@[simp] theorem Site.rev_tag (S : Site K V T) : S.rev.tag = S.tag := rfl
@[simp] theorem Site.rev_run (S : Site K V T) (t : T) (a : Form K V) (i : Bit) :
    S.rev.run t a i = (S.run t a i)ᵀ := rfl

variable {A B C D}
section
variable [Fintype T]

theorem tally_rot (a b c d : Form K V) : tally B C D A b c d a = tally A B C D a b c d := by
  unfold tally
  exact sum_congr rfl fun _ _ => by ring

theorem Works.rot (h : Works A B C D) : Works B C D A := by
  intro b c d a j k l i
  simp_rw [loop_rot (A.run _ a i)]
  rw [h a b c d i j k l, tally_rot a b c d]
  unfold pulse
  congr 1
  grind

theorem Live.rot (h : Live A B C D) : Live B C D A := by
  obtain ⟨a,b,c,d,h⟩ := h
  exact ⟨b,c,d,a,by rwa [tally_rot]⟩

theorem tally_rev (a b c d : Form K V) :
    tally D.rev C.rev B.rev A.rev d c b a = tally A B C D a b c d := by
  unfold tally
  exact sum_congr rfl fun _ _ => by simp; ring

theorem Works.rev (h : Works A B C D) : Works D.rev C.rev B.rev A.rev := by
  intro d c b a l k j i
  simp only [Site.rev_run, loop_rev, tally_rev]
  rw [h a b c d i j k l]
  unfold pulse
  congr 1
  grind

theorem Live.rev (h : Live A B C D) : Live D.rev C.rev B.rev A.rev := by
  obtain ⟨a,b,c,d,h⟩ := h
  exact ⟨d,c,b,a,by rwa [tally_rev]⟩

end

theorem read_one {x : V} (hx : x ≠ 0) : ∃ f : Form K V, f x = 1 := by
  obtain ⟨f,h,_⟩ := Submodule.exists_le_ker_of_notMem
    (show x ∉ (⊥ : Submodule K V) by simpa)
  exact ⟨(f x)⁻¹ • f, by simp [h]⟩

def Apart (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V] (x y : V) :=
  x ∉ Submodule.span K ({y} : Set V)

theorem Apart.read {x y : V} (h : Apart K x y) : ∃ f : Form K V, f x = 1 ∧ f y = 0 := by
  obtain ⟨f,hf,hy⟩ := Submodule.exists_le_ker_of_notMem h
  have H : f y = 0 := hy (Submodule.subset_span (by simp))
  exact ⟨(f x)⁻¹ • f, by simp [hf], by simp [H]⟩

theorem Apart.flip {x y : V} (h : Apart K x y) (hy : y ≠ 0) : Apart K y x := by
  obtain ⟨f,hx,hf⟩ := h.read
  intro e
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp e
  have : a = 0 := by simpa [hx,hf] using congrArg f ha
  exact hy (by rw [← ha,this,zero_smul])

theorem notApart {x y : V} (h : ¬ Apart K x y) : ∃ c : K, c • y = x :=
  Submodule.mem_span_singleton.mp (not_not.mp h)

end Tapes.Cycle
