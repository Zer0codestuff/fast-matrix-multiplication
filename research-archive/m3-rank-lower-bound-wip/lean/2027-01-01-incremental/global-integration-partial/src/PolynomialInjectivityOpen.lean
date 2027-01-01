import PolynomialKernelOpen
import MatrixMapInjective

/-! A rank open preserves injectivity and noninjectivity of the
actual matrix maps, and a field extension preserves that rank. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
variable {K X P Q:Type*} [Field K] [Finite X] [Fintype P] [Fintype Q] [DecidableEq Q]

theorem polynomial_matrix_injective_open (A:P→Q→MvPolynomial X K):
    ∃p:MvPolynomial X K,p≠0∧∀eta:X→K,eval eta p≠0→
      (Function.Injective (specializedMatrix A eta).mulVecLin↔Function.Injective (symbolicMatrix A).mulVecLin) := by
  obtain ⟨p,hp,hOpen⟩:=polynomial_column_span_open A
  refine ⟨p,hp,?_⟩
  intro eta hη
  have hh:=hOpen eta hη
  change Module.finrank K (Submodule.span K (Set.range (specializedMatrix A eta).col))=
    Module.finrank (PolyFraction X K) (Submodule.span (PolyFraction X K) (Set.range (symbolicMatrix A).col)) at hh
  rw [Matrix.finrank_span_range_col,Matrix.finrank_span_range_col] at hh
  have hA:=(specializedMatrix A eta).mulVecLin.finrank_range_add_finrank_ker
  have hB:=(symbolicMatrix A).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card] at hA hB
  have he:Module.finrank K (specializedMatrix A eta).mulVecLin.ker=
      Module.finrank (PolyFraction X K) (symbolicMatrix A).mulVecLin.ker:=by omega
  rw [←LinearMap.ker_eq_bot,←LinearMap.ker_eq_bot,←Submodule.finrank_eq_zero,←Submodule.finrank_eq_zero,he]

theorem nonzero_matrix_kernel_of_not_injective {F:Type*} [Field F]
    (M:Matrix P Q F) (h:¬Function.Injective M.mulVecLin):
    ∃x:Q→F,x≠0∧M.mulVec x=0:=by
  obtain ⟨x,hx,hx0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h0=>h (LinearMap.ker_eq_bot.mp h0))
  exact ⟨x,hx0,LinearMap.mem_ker.mp hx⟩

set_option pp.fullNames true
#print axioms polynomial_matrix_injective_open
#print axioms nonzero_matrix_kernel_of_not_injective
end M3Integration
