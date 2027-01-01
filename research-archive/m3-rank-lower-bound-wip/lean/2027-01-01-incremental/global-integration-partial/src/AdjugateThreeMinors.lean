import Mathlib.LinearAlgebra.Matrix.Adjugate
import Lean.Elab.Tactic.Omega

/-! Literal adjugate minors in dimension three. The ordered pair
classification has just nine cases, no repeated finite enumeration. -/
open scoped Matrix BigOperators
namespace M3Integration
variable {R:Type*} [CommRing R]
private theorem eq_of_neg_add_zero {a b:R} (h:-a+b=0):a=b := by
  have he:b-a=0:=by rw [sub_eq_add_neg,add_comm];exact h
  exact (sub_eq_zero.mp he).symm

theorem adjugate_zero_minors (M:Matrix (Fin 3) (Fin 3) R) (h:M.adjugate=0) :
    ∀ p q i j,M p i*M q j=M p j*M q i := by
  have ha (p q:Fin 3):M.adjugate p q=0:=by rw [h,Matrix.zero_apply]
  have h00:=ha 0 0
  have h01:=ha 0 1
  have h02:=ha 0 2
  have h10:=ha 1 0
  have h11:=ha 1 1
  have h12:=ha 1 2
  have h20:=ha 2 0
  have h21:=ha 2 1
  have h22:=ha 2 2
  simp only [Matrix.adjugate_fin_three,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  have m00:M 1 1*M 2 2=M 1 2*M 2 1 := sub_eq_zero.mp h00
  have m01:M 0 1*M 2 2=M 0 2*M 2 1 := eq_of_neg_add_zero h01
  have m02:M 0 1*M 1 2=M 0 2*M 1 1 := sub_eq_zero.mp h02
  have m10:M 1 0*M 2 2=M 1 2*M 2 0 := eq_of_neg_add_zero h10
  have m11:M 0 0*M 2 2=M 0 2*M 2 0 := sub_eq_zero.mp h11
  have m12:M 0 0*M 1 2=M 0 2*M 1 0 := eq_of_neg_add_zero h12
  have m20:M 1 0*M 2 1=M 1 1*M 2 0 := sub_eq_zero.mp h20
  have m21:M 0 0*M 2 1=M 0 1*M 2 0 := eq_of_neg_add_zero h21
  have m22:M 0 0*M 1 1=M 0 1*M 1 0 := sub_eq_zero.mp h22
  have hordered (p q i j:Fin 3) (hp:p<q) (hi:i<j):M p i*M q j=M p j*M q i := by
    have hpairs (x y:Fin 3) (h:x<y):(x=0∧y=1)∨(x=0∧y=2)∨(x=1∧y=2) := by omega
    rcases hpairs p q hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases hpairs i j hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals first | exact m00 | exact m01 | exact m02 | exact m10 | exact m11 | exact m12 | exact m20 | exact m21 | exact m22
  have hrows (p q i j:Fin 3) (hi:i<j):M p i*M q j=M p j*M q i := by
    rcases lt_trichotomy p q with h|h|h
    · exact hordered p q i j h hi
    · subst q;exact mul_comm _ _
    · calc
        M p i*M q j=M q j*M p i := mul_comm _ _
        _=M q i*M p j := (hordered q p i j h hi).symm
        _=M p j*M q i := mul_comm _ _
  intro p q i j
  rcases lt_trichotomy i j with hi|hi|hi
  · exact hrows p q i j hi
  · subst j;rfl
  · exact (hrows p q j i hi).symm


set_option pp.fullNames true
#print axioms adjugate_zero_minors
end M3Integration
