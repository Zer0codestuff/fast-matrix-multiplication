module
public import Tapes.Classification

/-! Coordinate definition of an exact return and its invariance under field extension. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset
open scoped Classical
variable {K V T : Type} [Field K] [AddCommGroup V] [Module K V]
variable {A B C D : Site K V T}

variable {X Y Z W L : Type} [Field L]

/-- At each vertex the two labels are the old and new registers. Each
binary physical output selects a matrix on the two original cycle edges. -/
abbrev Chart (K X : Type) := X → X → Bit → Sq K

def hasRank (F : X → Y → Z → W → K) (r : ℕ) :=
  ∃ (x : Fin r → X → K) (y : Fin r → Y → K) (z : Fin r → Z → K) (p : Fin r → W → K),
    ∀ a b c d, F a b c d = ∑ t, x t a * y t b * z t c * p t d

def Returns [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] (F : X → Y → Z → W → K) :=
  ∃ (A : Chart K X) (B : Chart K Y) (C : Chart K Z) (D : Chart K W),
    ∀ a b c d i j k l,
      ∑ x, ∑ y, ∑ z, ∑ p, F x y z p *
        loop (A x a i) (B y b j) (C z c k) (D p d l) = pulse i j k l (F a b c d)

def Nonzero (F : X → Y → Z → W → K) := ∃ a b c d, F a b c d ≠ 0

def extend (f : K →+* L) (F : X → Y → Z → W → K) : X → Y → Z → W → L :=
  fun a b c d => f (F a b c d)

theorem Nonzero.extend {F : X → Y → Z → W → K} (h : Nonzero F) (f : K →+* L) :
    Nonzero (extend f F) := by
  obtain ⟨a,b,c,d,h⟩ := h
  exact ⟨a,b,c,d,(map_ne_zero_iff f f.injective).mpr h⟩

theorem hasRank.extend {F : X → Y → Z → W → K} {r : ℕ} (h : hasRank F r) (f : K →+* L) :
    hasRank (extend f F) r := by
  obtain ⟨x,y,z,p,h⟩ := h
  refine ⟨fun i j => f (x i j),fun i j => f (y i j),fun i j => f (z i j),
    fun i j => f (p i j),fun a b c d => ?_⟩
  simp only [Cycle.extend, h, map_sum,map_mul]

theorem loop_map (f : K →+* L) (a b c d : Sq K) :
    f (loop a b c d) = loop (a.map f) (b.map f) (c.map f) (d.map f) := by
  simp only [loop_four,map_sum,map_mul,Matrix.map_apply]

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

theorem Returns.extend {F : X → Y → Z → W → K} (h : Returns F) (f : K →+* L) :
    Returns (extend f F) := by
  obtain ⟨A,B,C,D,h⟩ := h
  refine ⟨fun x a i => (A x a i).map f,fun y b j => (B y b j).map f,
    fun z c k => (C z c k).map f, fun p d l => (D p d l).map f,?_⟩
  intro a b c d i j k l
  have e := congrArg f (h a b c d i j k l)
  simpa only [Cycle.extend,map_sum,map_mul,loop_map,pulse,apply_ite f,map_zero] using e

theorem swapFour [Fintype T] (f : T → X → Y → Z → W → K) :
    ∑ t, ∑ x, ∑ y, ∑ z, ∑ p, f t x y z p =
      ∑ x, ∑ y, ∑ z, ∑ p, ∑ t, f t x y z p := by
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]

theorem loop_expand (x : X → K) (y : Y → K) (z : Z → K) (p : W → K)
    (a : X → Sq K) (b : Y → Sq K) (c : Z → Sq K) (d : W → Sq K) :
    loop (∑ i, x i • a i) (∑ j, y j • b j) (∑ k, z k • c k) (∑ l, p l • d l) =
      ∑ i, ∑ j, ∑ k, ∑ l, x i * y j * z k * p l * loop (a i) (b j) (c k) (d l) := by
  unfold loop
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, trace_sum]
  apply sum_congr rfl; intro i _
  rw [Finset.mul_sum _ _ (x i • a i), Finset.sum_mul, Finset.sum_mul, trace_sum]
  apply sum_congr rfl; intro j _
  rw [Finset.mul_sum _ _ (x i • a i * y j • b j), Finset.sum_mul, trace_sum]
  apply sum_congr rfl; intro k _
  rw [Finset.mul_sum, trace_sum]
  apply sum_congr rfl; intro l _
  simp only [smul_mul_assoc, mul_smul_comm,trace_smul,smul_eq_mul,mul_assoc]
  ring

def act (A : Chart K X) (x : T → X → K) (t : T) (a : X) (i : Bit) : Sq K :=
  ∑ r, x t r • A r a i

theorem regroup [Fintype T] {F : X → Y → Z → W → K}
    {x : T → X → K} {y : T → Y → K} {z : T → Z → K} {p : T → W → K}
    (h : ∀ a b c d, F a b c d = ∑ t, x t a * y t b * z t c * p t d)
    (A : Chart K X) (B : Chart K Y) (C : Chart K Z) (D : Chart K W)
    (a : X) (b : Y) (c : Z) (d : W) (i j k l : Bit) :
    ∑ t, loop (act A x t a i) (act B y t b j) (act C z t c k) (act D p t d l) =
    ∑ r, ∑ s, ∑ u, ∑ v, F r s u v * loop (A r a i) (B s b j) (C u c k) (D v d l) := by
  simp only [act,loop_expand]
  rw [swapFour]
  simp only [h,Finset.sum_mul]

end Tapes.Cycle
