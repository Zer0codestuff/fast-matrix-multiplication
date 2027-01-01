import OffDiagonalConic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Projective offdiagonal pencil count: at most three all-nonzero
rank-one completions unless the cubic cycle condition is an identity. -/
open scoped Matrix BigOperators
namespace M3Integration
open Module
variable {K J:Type*} [Field K] [Fintype J]

noncomputable def rootTag (l m:K) : Fin 3 := by
  classical
  exact if l=0 then 0 else if m=0 then 1 else 2

theorem rootTag_proportional
    (A B l m l' m':K)
    (hAB:A≠0 ∨ B≠0)
    (h0:l≠0 ∨ m≠0) (h0':l'≠0 ∨ m'≠0)
    (h:l*m*(l*A+m*B)=0) (h':l'*m'*(l'*A+m'*B)=0)
    (htag:rootTag l m=rootTag l' m') :
    ∃ c:K,c≠0 ∧ l'=c*l ∧ m'=c*m := by
  classical
  by_cases hl:l=0
  · have hl':l'=0 := by
      by_contra hn
      by_cases hm':m'=0 <;> simp [rootTag,hl,hn,hm'] at htag
    have hm:m≠0:=h0.resolve_left (not_not_intro hl)
    have hm':m'≠0:=h0'.resolve_left (not_not_intro hl')
    exact ⟨m'/m,div_ne_zero hm' hm,by simp [hl,hl'],by field_simp⟩
  · have hl':l'≠0 := by
      intro hz
      by_cases hm:m=0 <;> simp [rootTag,hl,hz,hm] at htag
    by_cases hm:m=0
    · have hm':m'=0 := by
        by_contra hn
        simp [rootTag,hl,hl',hm,hn] at htag
      exact ⟨l'/l,div_ne_zero hl' hl,by field_simp,by simp [hm,hm']⟩
    · have hm':m'≠0 := by
        intro hz
        simp [rootTag,hl,hl',hm,hz] at htag
      have hE:l*A+m*B=0:=(mul_eq_zero.mp h).resolve_left (mul_ne_zero hl hm)
      have hE':l'*A+m'*B=0:=(mul_eq_zero.mp h').resolve_left (mul_ne_zero hl' hm')
      have hB:B≠0 := by
        intro hB
        have hA:A≠0:=hAB.resolve_right (not_not_intro hB)
        rw [hB,mul_zero,add_zero] at hE
        exact mul_ne_zero hl hA hE
      have hdet:(l*m'-l'*m)*B=0 := by
        calc
          _ = l*(l'*A+m'*B)-l'*(l*A+m*B) := by ring
          _ = 0 := by rw [hE,hE',mul_zero,mul_zero,sub_self]
      have he:=sub_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_right hB)
      refine ⟨l'/l,div_ne_zero hl' hl,by field_simp,?_⟩
      field_simp [hl]
      linear_combination he

theorem offPencil_all_nonzero_count
    (x y:Fin 3→K) (a b:J→Fin 3→K) (l m:J→K)
    (hAB:cycleLinearCoefficient x y≠0 ∨ cycleQuadraticCoefficient x y≠0)
    (hpar:∀ j,l j≠0 ∨ m j≠0)
    (hOff:∀ j i k,i≠k→a j i*b j k=offPencil x y (l j) (m j) i k)
    (hNZ:∀ j i k,i≠k→a j i*b j k≠0)
    (hDistinct:∀ j k,j≠k→Matrix.vecMulVec (a k) (b k)∉K∙Matrix.vecMulVec (a j) (b j)) :
    Fintype.card J≤3 := by
  classical
  have hroot (j:J) : l j*m j*(l j*cycleLinearCoefficient x y+m j*cycleQuadraticCoefficient x y)=0 := by
    rw [←cycle_pencil_factor]
    have hh:=cycle_rankone (a j) (b j)
    unfold cycleDifference at hh ⊢
    simp only [Matrix.vecMulVec_apply] at hh
    rw [←hOff j 0 1 (by decide),←hOff j 1 2 (by decide),←hOff j 2 0 (by decide),
      ←hOff j 0 2 (by decide),←hOff j 2 1 (by decide),←hOff j 1 0 (by decide)]
    exact hh
  let f:J→Fin 3:=fun j=>rootTag (l j) (m j)
  have hf:Function.Injective f := by
    intro j k he
    by_contra hjk
    obtain ⟨c,hc,hl,hm⟩:=rootTag_proportional _ _ _ _ _ _ hAB (hpar j) (hpar k) (hroot j) (hroot k) he
    have hoff (i z:Fin 3) (hiz:i≠z) : a k i*b k z=(c • a j) i*b j z := by
      rw [hOff k i z hiz,hl,hm]
      change c*l j+(c*m j)*x i*y z=(c*a j i)*b j z
      calc
        _ = c*(l j+m j*x i*y z) := by ring
        _ = c*(a j i*b j z) := by rw [←show a j i*b j z=l j+m j*x i*y z from hOff j i z hiz]
        _ = _ := by ring
    have hC:=rankone_completion_unique (a k) (b k) (c • a j) (b j) (hNZ k) hoff
    apply hDistinct j k hjk
    refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
    rw [hC]
    ext i z
    simp [Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
  have hh:=Fintype.card_le_of_injective f hf
  simpa using hh

theorem offPencil_four_forces_identity
    (x y:Fin 3→K) (a b:J→Fin 3→K) (l m:J→K)
    (hJ:4≤Fintype.card J)
    (hpar:∀ j,l j≠0 ∨ m j≠0)
    (hOff:∀ j i k,i≠k→a j i*b j k=offPencil x y (l j) (m j) i k)
    (hNZ:∀ j i k,i≠k→a j i*b j k≠0)
    (hDistinct:∀ j k,j≠k→Matrix.vecMulVec (a k) (b k)∉K∙Matrix.vecMulVec (a j) (b j)) :
    ∀ l m:K,cycleDifference (offPencil x y l m)=0 := by
  have hzero : cycleLinearCoefficient x y=0 ∧ cycleQuadraticCoefficient x y=0 := by
    by_contra h
    have hAB : cycleLinearCoefficient x y ≠ 0 ∨ cycleQuadraticCoefficient x y ≠ 0 := by
      by_cases hA : cycleLinearCoefficient x y=0
      · exact Or.inr (fun hB=>h ⟨hA,hB⟩)
      · exact Or.inl hA
    have hh:=offPencil_all_nonzero_count x y a b l m hAB hpar hOff hNZ hDistinct
    omega
  intro l m
  rw [cycle_pencil_factor,hzero.1,hzero.2]
  ring

theorem completion_in_normalizedBank (W:Submodule K (MatThree K))
    (hdiag:∀ M:MatThree K,(∀ i j,i≠j→M i j=0)→M∈W)
    (x y:Fin 3→K) (hP:∀ l m,offPencil x y l m∈W)
    (l m:K) (hcycle:cycleDifference (offPencil x y l m)=0) :
    Matrix.vecMulVec (completionLeft (offPencil x y l m)) (completionRight (offPencil x y l m))∈W := by
  let M:=offPencil x y l m
  let C:=Matrix.vecMulVec (completionLeft M) (completionRight M)
  have hw : C-completionScale M • M∈W := by
    apply hdiag
    intro i j hij
    change completionLeft M i*completionRight M j-completionScale M*M i j=0
    rw [completion_offDiagonal M hcycle i j hij,sub_self]
  have hsum:=W.add_mem hw (W.smul_mem (completionScale M) (hP l m))
  change C ∈ W
  convert hsum using 1
  abel

#print axioms rootTag_proportional
#print axioms offPencil_all_nonzero_count
#print axioms offPencil_four_forces_identity
#print axioms completion_in_normalizedBank
end M3Integration
