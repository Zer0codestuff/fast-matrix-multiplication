import RationalMDSHankel
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Set.Finite.Lattice

/-! Any finite projective quadratic-node family admits a common affine
chart. Explicit triangular change of quadratic basis, valid in every
characteristic including two. -/
open scoped Matrix BigOperators
namespace M3Integration.RationalConic
variable {K J:Type*} [Field K] [Infinite K] [Fintype J]

def quadShear (r:K) : (Fin 3→K)≃ₗ[K](Fin 3→K) where
  toFun z:=![z 0-2*r*z 1+r^2*z 2,z 1-r*z 2,z 2]
  invFun z:=![z 0+2*r*z 1+r^2*z 2,z 1+r*z 2,z 2]
  left_inv z:=by funext j;fin_cases j <;> simp <;> ring
  right_inv z:=by funext j;fin_cases j <;> simp <;> ring
  map_add' x y:=by funext j;fin_cases j <;> simp <;> ring
  map_smul' c z:=by
    funext j
    fin_cases j <;> simp [Pi.smul_apply,smul_eq_mul] <;> ring

theorem quadShear_binary (r l m:K) :
    quadShear r (binaryQuadratic (l+r*m) m)=binaryQuadratic l m := by
  funext j
  fin_cases j <;> simp [quadShear,binaryQuadratic] <;> ring

theorem binaryQuadratic_affine (l m:K) (hl:l≠0) :
    binaryQuadratic l m=l^2 • binaryQuadratic 1 (m/l) := by
  funext j
  fin_cases j <;> simp [binaryQuadratic,Pi.smul_apply,smul_eq_mul] <;> field_simp [hl] <;> ring

theorem affine_chart_avoids_finite_infinity (l m:J→K)
    (h:∀ j,l j≠0 ∨ m j≠0) :
    ∃ r:K,∀ j,l j+r*m j≠0 := by
  classical
  let B:=⋃ j:J,{r:K | l j+r*m j=0}
  have hB:B.Finite := by
    apply Set.finite_iUnion
    intro j
    apply Set.Subsingleton.finite
    intro r hr s hs
    change l j+r*m j=0 at hr
    change l j+s*m j=0 at hs
    have hm:m j≠0 := by
      intro he
      simp [he] at hr
      exact (h j).elim (fun h=>h hr) (fun h=>h he)
    exact mul_right_cancel₀ hm (by linear_combination hr-hs)
  obtain ⟨r,hr⟩:=hB.infinite_compl.nonempty
  exact ⟨r,fun j he=>hr (Set.mem_iUnion.mpr ⟨j,he⟩)⟩

theorem common_affine_conic_chart
    (a b:J→Fin 3→K)
    (hDistinct:∀ j k,j≠k→Matrix.vecMulVec (a k) (b k)∉K∙Matrix.vecMulVec (a j) (b j))
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (h:∀ j:J,∃ l m c d:K,(l≠0 ∨ m≠0) ∧ c≠0 ∧ d≠0 ∧
        a j=c • A (binaryQuadratic l m) ∧ b j=d • B (binaryQuadratic l m)) :
    ∃ A' B':(Fin 3→K)≃ₗ[K](Fin 3→K),∃ t c d:J→K,
      Function.Injective t ∧ (∀ j,c j≠0) ∧ (∀ j,d j≠0) ∧
      (∀ j,a j=c j • A' (binaryQuadratic 1 (t j))) ∧
      (∀ j,b j=d j • B' (binaryQuadratic 1 (t j))) := by
  classical
  choose l m c d hlm hc hd hA hB using h
  obtain ⟨r,hr⟩:=affine_chart_avoids_finite_infinity l m hlm
  let L:=fun j=>l j+r*m j
  let t:=fun j=>m j/L j
  let A':=(quadShear r).trans A
  let B':=(quadShear r).trans B
  let c':=fun j=>c j*(L j)^2
  let d':=fun j=>d j*(L j)^2
  have hc' (j:J):c' j≠0:=mul_ne_zero (hc j) (pow_ne_zero _ (hr j))
  have hd' (j:J):d' j≠0:=mul_ne_zero (hd j) (pow_ne_zero _ (hr j))
  have hA' (j:J):a j=c' j • A' (binaryQuadratic 1 (t j)) := by
    rw [hA,←quadShear_binary r (l j) (m j),show l j+r*m j=L j from rfl,
      binaryQuadratic_affine _ _ (hr j)]
    simp [A',c',t,L,map_smul,smul_smul]
  have hB' (j:J):b j=d' j • B' (binaryQuadratic 1 (t j)) := by
    rw [hB,←quadShear_binary r (l j) (m j),show l j+r*m j=L j from rfl,
      binaryQuadratic_affine _ _ (hr j)]
    simp [B',d',t,L,map_smul,smul_smul]
  refine ⟨A',B',t,c',d',?_ ,hc',hd',hA',hB'⟩
  intro j k he
  by_contra hn
  apply hDistinct j k hn
  refine Submodule.mem_span_singleton.mpr ⟨c' k*d' k/(c' j*d' j),?_⟩
  rw [hA' j,hB' j,hA' k,hB' k,←he]
  ext p q
  simp only [Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [hc' j,hd' j] <;> ring

#print axioms quadShear_binary
#print axioms binaryQuadratic_affine
#print axioms affine_chart_avoids_finite_infinity
#print axioms common_affine_conic_chart
end M3Integration.RationalConic
