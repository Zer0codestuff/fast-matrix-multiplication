module
public import Tapes.Pencil

/-! A two-edge path with arbitrary middle register. A common null space is removed by rank-nullity. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset
open scoped Classical
variable {K V T : Type} [Field K] [AddCommGroup V] [Module K V]
variable {A B C D : Site K V T}

namespace Path
variable {U W : Type} [AddCommGroup U] [Module K U]
abbrev Pairing (K U : Type) [Field K] [AddCommGroup U] [Module K U] :=
  U →ₗ[K] U →ₗ[K] K
abbrev Bank (U : Type) := Bit → U
variable (H : W → Pairing K U)

def wire (b : Bit → Bit → W) : Pairing K (Bank U) :=
  LinearMap.mk₂ K (fun a c => ∑ i, ∑ j, H (b i j) (a i) (c j))
    (by intros; simp only [Pi.add_apply, map_add, LinearMap.add_apply, sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_sum])
    (by intros; simp only [Pi.add_apply, map_add, sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, map_smul, smul_sum])

def left : Bank U →ₗ[K] Bit → W → U → K where
  toFun a i b c := H b (a i) c
  map_add' x y := by ext; simp
  map_smul' t x := by ext; simp

def right : Bank U →ₗ[K] Bit → W → U → K where
  toFun c i b a := H b a (c i)
  map_add' x y := by ext; simp
  map_smul' t x := by ext; simp

theorem wire_subst (b : Bit → Bit → W) {a a' c c' : Bank U}
    (l : left H a = left H a') (r : right H c = right H c') :
    wire H b a c = wire H b a' c' := by
  change (∑ i, ∑ j, H _ (a i) (c j)) = ∑ i, ∑ j, H _ (a' i) (c' j)
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact (congrFun (congrFun (congrFun l i) (b i j)) (c j)).trans
    (congrFun (congrFun (congrFun r j) (b i j)) (a' i))

theorem cancel [FiniteDimensional K U] (L R : Module.End K (Bank U))
    (B : W → Bit → Bit → Bit → W) (f : Row K) (j : Bit) (fj : f j ≠ 0)
    (h : ∀ a c b k, wire H (B b k) (L a) (R c) = f k * ∑ i, H b (a i) (c i))
    (x z : Bank U) (b : W) (k : Bit) :
    f j * wire H (B b k) x z = f k * wire H (B b j) x z := by
  have hl : LinearMap.ker ((left H).comp L) ≤ LinearMap.ker (left H) := by
    intro a ha
    have e : left H (L a) = left H 0 := (LinearMap.mem_ker.mp ha).trans (map_zero _).symm
    apply LinearMap.mem_ker.mpr
    funext i b c
    have he := h a (Pi.single i c) b j
    rw [wire_subst H _ e rfl, map_zero, LinearMap.zero_apply] at he
    have hh := (mul_eq_zero.mp he.symm).resolve_left fj
    change H b (a i) c = 0
    rcases bit_cases i with rfl|rfl <;> simpa [Pi.single_apply] using hh
  have hr : LinearMap.ker ((right H).comp R) ≤ LinearMap.ker (right H) := by
    intro c hc
    have e : right H (R c) = right H 0 := (LinearMap.mem_ker.mp hc).trans (map_zero _).symm
    apply LinearMap.mem_ker.mpr
    funext i b a
    have he := h (Pi.single i a) c b j
    rw [wire_subst H _ rfl e, map_zero] at he
    have hh := (mul_eq_zero.mp he.symm).resolve_left fj
    change H b a (c i) = 0
    rcases bit_cases i with rfl|rfl <;> simpa [Pi.single_apply] using hh
  have eL := sameRange (LinearMap.range_comp_le_range L (left H)) hl
  have eR := sameRange (LinearMap.range_comp_le_range R (right H)) hr
  obtain ⟨a,ha⟩ : ∃ a, left H (L a) = left H x :=
    show left H x ∈ LinearMap.range ((left H).comp L) from eL.symm ▸ LinearMap.mem_range_self _ x
  obtain ⟨c,hc⟩ : ∃ c, right H (R c) = right H z :=
    show right H z ∈ LinearMap.range ((right H).comp R) from eR.symm ▸ LinearMap.mem_range_self _ z
  rw [← wire_subst H _ ha hc, ← wire_subst H (B b j) ha hc, h, h]
  ring


abbrev Read (K U : Type) [Field K] [AddCommGroup U] [Module K U] :=
  Bit → Bit → U →ₗ[K] Bank U

def gather (A : Read K U) (q : Row K) : Module.End K (Bank U) where
  toFun a := ∑ i, ∑ r, q r • A i r (a i)
  map_add' _ _ := by simp only [Pi.add_apply, map_add, smul_add, sum_add_distrib]
  map_smul' t a := by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

def pack (F : Pairing K (Bank U)) (A C : Read K U) (a c : U) (i k : Bit) (M : Sq K) :=
  ∑ r, ∑ w, M w r * F (A i r a) (C k w c)

theorem gather_wire (F : Pairing K (Bank U)) (A C : Read K U) (a c : Bank U) (p q : Row K) :
    F (gather A q a) (gather C p c) =
      ∑ i, ∑ k, pack F A C (a i) (c k) i k (vecMulVec p q) := by
  simp only [gather, LinearMap.coe_mk, AddHom.coe_mk, map_add,
    map_smul, LinearMap.smul_apply, pack, vecMulVec_apply,
    Fin.sum_univ_two, smul_eq_mul, LinearMap.add_apply]
  ring

theorem pack_sum (F : Pairing K (Bank U)) (A C : Read K U) (a c : U) (i k : Bit)
    (M : Bit → Sq K) (f : Row K) :
    pack F A C a c i k (∑ l, f l • M l) = ∑ l, f l * pack F A C a c i k (M l) := by
  simp only [pack, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem impossible [FiniteDimensional K U] [IsAlgClosed K] (A C : Read K U)
    (B : W → Bit → Bit → Bit → W) (M : Bit → Sq K)
    (h : ∀ a b c i j k l,
      pack (wire H (B b j)) A C a c i k (M l) = pulse i j k l (H b a c))
    (nz : ∃ a b c, H b a c ≠ 0) : False := by
  obtain ⟨f,g,p,q,⟨j,fj⟩,_,_,hpq⟩ := pencil M
  have E (a c : Bank U) (b : W) (k : Bit) :
      wire H (B b k) (gather A q a) (gather C p c) = f k * ∑ i, H b (a i) (c i) := by
    rw [gather_wire, ← hpq]
    simp only [pack_sum,h,pulse,mul_ite,mul_zero,ite_and]
    rcases bit_cases k with rfl|rfl <;> simp [mul_add]
  obtain ⟨a,b,c,hne⟩ := nz
  obtain ⟨k,hk⟩ : ∃ k : Bit, j ≠ k := by
    rcases bit_cases j with rfl|rfl
    · exact ⟨1,by decide⟩
    · exact ⟨0,by decide⟩
  have kill : f j * pack (wire H (B b k)) A C a c 0 0 (M k) =
      f k * pack (wire H (B b j)) A C a c 0 0 (M k) := by
    unfold pack
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun r _ => sum_congr rfl fun w _ => ?_
    rw [mul_left_comm, cancel H _ _ B f j fj E, mul_left_comm]
  rw [h,h] at kill
  simp [pulse,fj,hk,hne] at kill

end Path
end Tapes.Cycle
