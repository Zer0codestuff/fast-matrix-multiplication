module
public import Tapes.Quota

/-! Orthogonality on a binary edge fixes one of its two boundary vectors. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset
open scoped Classical
variable {K V T : Type} [Field K] [AddCommGroup V] [Module K V]
variable {A B C D : Site K V T}

theorem nonzero_entry {m : Sq K} (h : m ≠ 0) : ∃ i j, m i j ≠ 0 := by
  by_contra! e
  exact h (Matrix.ext e)

theorem thin_of_zero {a : Slice K} {Y : Sq K} (hy : Y ≠ 0) (h : ∀ i, a i * Y = 0) :
    ThinR a := by
  obtain ⟨r,j,hr⟩ := nonzero_entry hy
  have E (i u : Bit) : a i u 0 * Y 0 j + a i u 1 * Y 1 j = 0 := by
    have e := congrArg (fun M : Sq K => M u j) (h i)
    simpa only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.zero_apply] using e
  rcases bit_cases r with rfl|rfl
  · refine ⟨![-Y 1 j / Y 0 j,1],fun i u => a i u 1, fun i => ?_⟩
    ext u v
    rcases bit_cases v with rfl|rfl
    · change a i u 0 = a i u 1 * (-Y 1 j / Y 0 j)
      rw [← mul_div_assoc, eq_div_iff hr]
      linear_combination E i u
    · change a i u 1 = a i u 1 * 1
      rw [mul_one]
  refine ⟨![1,-Y 0 j / Y 1 j],fun i u => a i u 0, fun i => ?_⟩
  ext u v
  rcases bit_cases v with rfl|rfl
  · change a i u 0 = a i u 0 * 1
    rw [mul_one]
  · change a i u 1 = a i u 0 * (-Y 0 j / Y 1 j)
    rw [← mul_div_assoc, eq_div_iff hr]
    linear_combination E i u

theorem ThinR.flip {a : Slice K} (h : ThinR (fun i => (a i)ᵀ)) : ThinL a := by
  obtain ⟨v,f,h⟩ := h
  exact ⟨v,f,fun i => by simpa using congrArg Matrix.transpose (h i)⟩

theorem thin_of_zero' {a : Slice K} {Y : Sq K} (hy : Y ≠ 0) (h : ∀ i, Y * a i = 0) :
    ThinL a := by
  apply ThinR.flip
  exact thin_of_zero (Y:=Yᵀ) (by simpa) (fun i => by rw [← transpose_mul,h,transpose_zero])

theorem ThinR.scale {a : Slice K} (h : ThinR a) (z : K) :
    ThinR (fun i => z • a i) := by
  obtain ⟨v,f,h⟩ := h
  exact ⟨v,fun i => z • f i, fun i => by simp only [h,smul_vecMulVec]⟩

theorem ThinR.transfer {t u : T} {a : Form K V} (h : ThinR (A.run u a))
    (e : ¬ Apart K (A.tag t) (A.tag u)) : ThinR (A.run t a) := by
  obtain ⟨z,hz⟩ := notApart e
  have e : A.run t a = (fun i => z • A.run u a i) := by
    funext i
    rw [Site.run,← hz,map_smul,LinearMap.smul_apply,Pi.smul_apply]
    rfl
  rw [e]
  exact h.scale z

theorem Active.rev {t : T} {a : Form K V} (h : Active A t a) : Active A.rev t a := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,by simpa using hi⟩

theorem Outside.rev {s t : T} (h : Outside A t s) : Outside A.rev t s := by
  obtain ⟨a,i,ha,hi⟩ := h
  exact ⟨a,i,ha,by simpa using hi⟩

variable [Fintype T]
theorem Full.clip (h : Full A B) {s t : T} {a : Form K V} (ha : High A s a)
    (out : Outside B t s) : ThinR (A.run t a) := by
  obtain ⟨b,j,hb,hm⟩ := out
  apply thin_of_zero hm
  intro i
  apply h.zero
  intro u
  rw [ha]
  split <;> simp_all

theorem Full.clipL (h : Full A B) {s t : T} {b : Form K V} (hb : High B s b)
    (out : Outside A t s) : ThinL (B.run t b) :=
  ThinR.flip (h.rev.clip (s:=s) (t:=t) (a:=b) hb out.rev)

theorem Full.force (h : Full A B) {s t : T} {a b : Form K V} (ha : High A s a)
    (act : Active A t a) (hb : b (B.tag s) = 0) : ThinL (B.run t b) := by
  obtain ⟨i,hi⟩ := act
  apply thin_of_zero' hi
  intro j
  apply h.zero
  intro u
  rw [ha]
  split <;> simp_all

theorem Full.forceR (h : Full A B) {s t : T} {a b : Form K V} (hb : High B s b)
    (act : Active B t b) (ha : a (A.tag s) = 0) : ThinR (A.run t a) := by
  obtain ⟨i,hi⟩ := act
  apply thin_of_zero hi
  intro j
  apply h.zero
  intro u
  rw [hb]
  split <;> simp_all

end Tapes.Cycle
