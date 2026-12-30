module
public import Tapes.Path

/-! The scalar-site obstruction and its unassisted specialization. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset
open scoped Classical
variable {K V T : Type} [Field K] [AddCommGroup V] [Module K V]
variable {A B C D : Site K V T}

open Path

def Site.get (S : Site K V T) (i r u : Bit) : Module.End K (Form K V) where
  toFun a := {
    toFun x := S.op x a i r u
    map_add' _ _ := by simp
    map_smul' _ _ := by simp }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def Site.incoming (S : Site K V T) : Read K (Form K V) :=
  fun i r => LinearMap.pi (fun u => S.get i r u)
def Site.outgoing (S : Site K V T) : Read K (Form K V) :=
  fun k w => LinearMap.pi (fun v => S.get k v w)

section
variable [Fintype T]

def core (A B C D : Site K V T) (d b : Form K V) : Pairing K (Form K V) :=
  LinearMap.mk₂ K (fun a c => tally A B C D a b c d)
    (by intros; simp [tally,add_mul,sum_add_distrib])
    (by intros; simp [tally,mul_assoc,mul_sum])
    (by intros; simp [tally,mul_add,add_mul,sum_add_distrib])
    (by intros; simp [tally,mul_sum]; exact sum_congr rfl fun _ _ => by ring)

set_option maxHeartbeats 800000 in
theorem pack_site (A B C D : Site K V T) (a b c d : Form K V) (i j k : Bit) (M : Sq K) :
    pack (wire (core A B C D d) (fun u v => B.get j u v b))
      A.incoming C.outgoing a c i k M =
      ∑ t, loop (A.run t a i) (B.run t b j) (C.run t c k) (d (D.tag t) • M) := by
  change (∑ r, ∑ w, M w r * ∑ u, ∑ v, ∑ t, A.run t a i r u * B.run t b j u v *
    C.run t c k v w * d (D.tag t)) = _
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2; ext r; arg 2; ext w; arg 2; ext u; rw [sum_comm]
  conv_lhs =>
    arg 2; ext r; arg 2; ext w; rw [sum_comm]
  conv_lhs =>
    arg 2; ext r; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  simp only [loop_four, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  ring

def Scalar (S : Site K V T) := ∃ x : V, ∀ t, ∃ c : K, c • x = S.tag t

/-- No assumption of independence or positivity is needed at the three
remaining sites. The number of summands can be arbitrary. -/
theorem noScalar [FiniteDimensional K V] [IsAlgClosed K] (h : Works A B C D)
    (hn : Live A B C D) (hs : Scalar D) : False := by
  obtain ⟨a,b,c,d,hn⟩ := hn
  obtain ⟨x,hx⟩ := hs
  have hd : d x ≠ 0 := by
    intro hz
    apply hn
    apply sum_eq_zero
    intro t _
    obtain ⟨l,hl⟩ := hx t
    rw [← hl, map_smul,hz,smul_zero,mul_zero]
  let M := fun l => (d x)⁻¹ • (D.op x d l)
  have he (t : T) (l : Bit) : d (D.tag t) • M l = D.run t d l := by
    obtain ⟨z,hz⟩ := hx t
    simp [Site.run, M, ← hz, smul_smul, hd]
  refine impossible (core A B C D d) A.incoming C.outgoing
    (fun b j u v => B.get j u v b) M ?_ ⟨a,b,c,hn⟩
  intro a b c i j k l
  rw [pack_site]
  simp_rw [he]
  exact h a b c d i j k l

end

def Plain (a b c d : Bit → Sq K) (z : K) :=
  ∀ i j k l, loop (a i) (b j) (c k) (d l) = pulse i j k l z

set_option maxHeartbeats 800000 in
/-- A single cycle never gives a nonzero scalar multiple of the crossing. -/
theorem noPlain [IsAlgClosed K] {A B C D : Bit → Sq K} {z : K}
    (hz : z ≠ 0) (h : Plain A B C D z) : False := by
  let H : K → Pairing K K := fun b => LinearMap.mul K K |>.comp (LinearMap.mulRight K b)
  let X : Read K K := fun i r => LinearMap.pi (fun u => LinearMap.mulRight K (A i r u))
  let Z : Read K K := fun k w => LinearMap.pi (fun v => LinearMap.mulRight K (C k v w))
  refine impossible H X Z (fun b j u v => b * B j u v) (fun l => z⁻¹ • D l) ?_
    ⟨1,1,1,by change (1:K)*1*1 ≠ 0; simp⟩
  intro a b c i j k l
  change (∑ r, ∑ w, (z⁻¹ • D l) w r * ∑ u, ∑ v, a * A i r u * (b * B j u v) *
    (c * C k v w)) = pulse i j k l (a*b*c)
  calc
    _ = z⁻¹ * (a*b*c) * loop (A i) (B j) (C k) (D l) := by
      simp only [loop_four, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
      ring
    _ = _ := by rw [h]; unfold pulse; split <;> first | simp only [mul_zero] | field_simp

end Tapes.Cycle
