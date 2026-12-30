module
public import Tapes.Rays

/-! Three distinct projective points can be normalized over the original field. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset
open scoped Classical
variable {K V T : Type} [Field K] [AddCommGroup V] [Module K V]
variable {A B C D : Site K V T}

section
variable {S : Site K V Tri}
structure Frame (S : Site K V Tri) where
  x : Form K V
  y : Form K V
  x0 : x (S.tag 0) ≠ 0
  x1 : x (S.tag 1) = 0
  x2 : x (S.tag 2) = 1
  y0 : y (S.tag 0) = 0
  y1 : y (S.tag 1) ≠ 0
  y2 : y (S.tag 2) = 1

theorem two_hits {x y z : V} (hx : Apart K x y) (hz : Apart K z y) :
    ∃ a : Form K V, a x ≠ 0 ∧ a y = 0 ∧ a z = 1 := by
  obtain ⟨a,ha,hy⟩ := hx.read
  obtain ⟨b,hb,hy'⟩ := hz.read
  by_cases e : b x = 0
  · by_cases f : a z = 0
    · exact ⟨a+b,by simp [ha,e],by simp [hy,hy'],by simp [f,hb]⟩
    exact ⟨(a z)⁻¹ • a,by simp [ha,f],by simp [hy],by simp [f]⟩
  exact ⟨b,e,hy',hb⟩

theorem Distinct.frame (h : Distinct S) : Nonempty (Frame S) := by
  obtain ⟨a,h0,h1,h2⟩ := two_hits (h 0 1 (by decide)) (h 2 1 (by decide))
  obtain ⟨b,k1,k0,k2⟩ := two_hits (h 1 0 (by decide)) (h 2 0 (by decide))
  exact ⟨a,b,h0,h1,h2,k0,k1,k2⟩

def Broad (S : Site K V Tri) (a : Form K V) :=
  ∀ i j, i ≠ j → a (S.tag i) ≠ 0 ∨ a (S.tag j) ≠ 0

theorem Frame.broad (p : Frame S) {u v : K} (h : u ≠ 0 ∨ v ≠ 0) :
    Broad S (u • p.x + v • p.y) := by
  intro i j hij
  rcases tri_cases i with rfl|rfl|rfl <;> rcases tri_cases j with rfl|rfl|rfl <;>
    simp [p.x0,p.x1,p.x2,p.y0,p.y1,p.y2] <;> grind

variable {A B : Site K V Tri}
theorem Frame.flip (p : Frame A) (q : Frame B) (h : Full A B) (t : Tri) (i j : Bit) :
    A.run t p.x i * B.run t q.y j = A.run t p.y i * B.run t q.x j := by
  apply h.swap
  intro s
  rcases tri_cases s with rfl|rfl|rfl <;>
    simp [p.y0,p.x1,p.x2,p.y2,q.y0,q.x1,q.x2,q.y2]

set_option maxHeartbeats 600000 in
theorem Frame.extend (p : Frame A) (q : Frame B) (h : Full A B) (t : Tri)
    (F : Sq K →ₗ[K] Sq K)
    (xx : ∀ i j, F (A.run t p.x i * B.run t q.x j) = 0)
    (xy : ∀ i j, F (A.run t p.x i * B.run t q.y j) = 0)
    (yy : ∀ i j, F (A.run t p.y i * B.run t q.y j) = 0) (M : Sq K) : F M = 0 := by
  have E (i j : Bit) (s : Tri) : F (h.free.sel.atTag t (s,i,j)) = 0 := by
    have e := xx i j
    have f := xy i j
    have g := yy i j
    rw [h.recover] at e f g
    simp only [Fin.sum_univ_three,p.y0,p.x1,p.x2,p.y2,q.y0,q.x1,q.x2,q.y2,
      zero_mul,mul_zero,one_mul,one_smul,zero_smul,zero_add,add_zero] at e f g
    rw [map_add, f, add_zero, map_smul] at e g
    rcases tri_cases s with rfl|rfl|rfl
    · exact (smul_eq_zero.mp e).resolve_left (mul_ne_zero p.x0 q.x0)
    · exact (smul_eq_zero.mp g).resolve_left (mul_ne_zero p.y1 q.y1)
    exact f
  obtain ⟨v,hv⟩ := h.generate t M
  rw [hv,map_sum]
  exact sum_eq_zero fun s _ => by rw [map_smul,E,smul_zero]

theorem Frame.active (p : Frame A) (q : Frame B) (h : Full A B) (t : Tri) :
    ∃ j r s, B.run t q.x j r s ≠ 0 ∨ B.run t q.y j r s ≠ 0 := by
  by_contra! hz
  have x (j : Bit) : B.run t q.x j = 0 := Matrix.ext fun r s => (hz j r s).1
  have y (j : Bit) : B.run t q.y j = 0 := Matrix.ext fun r s => (hz j r s).2
  have he := p.extend q h t LinearMap.id (by simp [x]) (by simp [y]) (by simp [y]) 1
  exact one_ne_zero he

end

theorem bridge (a b : Sq K) (i j r s : Bit) :
    (a * Matrix.single r s (1:K) * b) i j = a i r * b s j := by
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and]

def sandwich (a b : Sq K) : Sq K →ₗ[K] Sq K :=
  (LinearMap.mulRight K b).comp (LinearMap.mulLeft K a)
theorem sandwich_apply (a b m : Sq K) : sandwich a b m = a * m * b := rfl

end Tapes.Cycle
