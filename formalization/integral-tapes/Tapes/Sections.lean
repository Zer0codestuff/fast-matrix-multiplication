module
public import Tapes.Mass

/-! Every marked coordinate yields two sections supported on one width index in the limit. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix
variable {n d : ℕ}

theorem big_wedge (t : K) (a b : Four K) :
    (bigTest n t).wedge a b = tile n ((smallTest t).wedge a b) := by
  simp only [Test.wedge,Test.A,Test.B,Test.C,Test.D,Test.E,smallTest,bigTest,
    ← tile_add,← tile_sub,← tile_smul,← tile_mul,tile_one]
theorem big_tail (A : Chart K) (t : K) (x : Ax) :
    (bigTest n t).tail A t x = tile n ((smallTest t).tail A t x) := by
  simp only [Test.tail,smallTest,bigTest,← tile_add,← tile_smul,tile_one]

def powers (a b : K) (d i : ℕ) := a ^ (d-i) * b ^ i
theorem grow_power (a b : K) {i : ℕ} (hi : i ≤ d+1) :
    powers a b (d+1) i = (if digit i = 0 then a else b) * powers a b d (i-1) := by
  cases i with
  | zero => simp [powers,digit,pow_succ]; ring
  | succ i =>
    have he : d+1-(i+1) = d-i := by omega
    simp [powers,digit,pow_succ,he]
    ring

namespace Chart
variable (G : Chart K) (t : K)
def mass (d i j : ℕ) := G.cubic * G.scalar ^ d *
  powers (G.fstForm 0 t) (G.fstForm 1 t) (d+3) i *
  powers (G.sndForm 0 t) (G.sndForm 1 t) d j

theorem mass_succ (i j : ℕ) (hi : i ≤ d+1+3) (hj : j ≤ d+1) :
    G.mass t (d+1) i j =
      G.scalar * (G.fstForm (digit i) t * G.sndForm (digit j) t) * G.mass t d (i-1) (j-1) := by
  unfold mass
  rw [grow_power _ _ (d:=d+3) hi,grow_power _ _ hj,pow_succ]
  rcases bits (digit i) with e|e <;> rcases bits (digit j) with f|f <;> simp [e,f] <;> ring

def headVector (i : ℕ) : Bit → K :=
  sign K (rev (Cube.trip i).1) •
    ((smallTest t).wedge (G.forms t ((Cube.trip i).2.1,0)) (G.forms t ((Cube.trip i).2.2,1))
      *ᵥ G.u.col (rev (Cube.trip i).1))

theorem head_mass (i : ℕ) (hi : i ≤ 3) : quad t (G.headVector t i) = G.mass t 0 i 0 := by
  rw [headVector,quad_smul,pow_two,sign_sq,one_mul,G.seed_mass]
  interval_cases i <;> norm_num only [mass,powers,Cube.trip,ite_true,ite_false] <;> ring

def vector : (d : ℕ) → ℕ → ℕ → Bit → K
  | 0,i,_ => G.headVector t i
  | k+1,i,j =>
    let x := (digit i,digit j)
    parity K x • ((smallTest t).tail G t (turn x) *ᵥ vector k (i-1) (j-1))

theorem vector_mass (i j : ℕ) (hi : i ≤ d+3) (hj : j ≤ d) :
    quad t (G.vector t d i j) = G.mass t d i j := by
  induction d generalizing i j with
  | zero =>
    have h : j = 0 := by omega
    subst j
    exact G.head_mass t i hi
  | succ d ih =>
    rw [vector,quad_smul,pow_two,parity_sq,one_mul,tail_mass,ih _ _ (by omega) (by omega),
      G.mass_succ t i j hi hj]

theorem tree_value (h : Fin n) (i j d : ℕ) :
    (model n G t).run (RingHom.id _) d (tree K h d i j) =
    wing h (G.vector t d i j) := by
  induction d generalizing i j with
  | zero =>
    rw [tree,Cube.root,Cube.stone,map_smulₛₗ,Reader.run_atom]
    simp only [model,big_wedge,tile_col,tile_wing,RingHom.id_apply,wing_smul,vector,headVector]
  | succ d ih =>
    rw [tree,jump,LinearMap.smul_apply,map_smulₛₗ,Reader.run_tick,ih]
    simp only [model,big_tail,tile_wing,RingHom.id_apply,wing_smul,vector]
end Chart

def duo (G : Chart K) (t : K) (g : Grid n d) : PairMat K :=
  twins t (G.vector t d g.2.1 g.2.2)
theorem duo_det (G : Chart K) (t : K) (g : Grid n d) :
    (duo G t g).det = G.mass t d g.2.1 g.2.2 := by
  rw [duo,twins_det]
  exact G.vector_mass t _ _ (Nat.le_of_lt_succ g.2.1.isLt) (Nat.le_of_lt_succ g.2.2.isLt)

namespace Normal
variable {P : Batch L n} {A : Chart L} {B : Chart (Red O)} (N : Normal O P A B)
  {R : Type} [CommRing R] (f : L →+* R) (t : R)

def output (x : Raw L (Lane n) d) (i : Bit) : Lane n → R :=
  let v := (N.reader f t).run f d x
  if i = 0 then v else (N.test f t).M *ᵥ v

theorem output_mem {x : Raw L (Lane n) d} (h : Rel P.cols x) (i : Bit) :
    ∃ c : Fin n → R, vary f t N.U N.W *ᵥ c = N.output f t x i := by
  obtain ⟨c,hc⟩ := N.read_bound f t h
  unfold output
  dsimp only
  split
  · exact ⟨_,hc⟩
  rw [← hc,← N.test_out]
  exact (N.F.extend f).stable (rx f t P A) (f ∘ P.normed A A.y) (f ∘ P.normed A A.z)
    (N.Jinv.map f) (size n) (N.test_inv f t) _ ⟨c,rfl⟩

theorem output_drops (φ : R →+* L) (e : ∀ a, φ (f a) = a) {s : Red O} (h : Falls O (φ t) s)
    {x : Raw L (Lane n) d} {g : Grid n d} (hv : Links O x (rep (Red O) g)) (i : Bit) :
    Links O (φ ∘ N.output f t x i) (wing g.1 ((duo B s g).col i)) := by
  have E := N.run_drops f φ e h hv
  rw [rep,B.tree_value] at E
  have H := (N.test_drops f φ e h).M.mulVec E
  simp only [bigTest,tile_wing] at H
  rcases bits i with rfl|rfl
  · simp only [output,ite_true]
    exact E
  simp only [output,show (1:Bit) ≠ 0 by decide,ite_false,ring_vec]
  exact H
end Normal
end Tapes.Rect
