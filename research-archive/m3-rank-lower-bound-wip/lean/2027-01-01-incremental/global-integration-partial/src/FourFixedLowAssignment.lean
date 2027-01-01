import FourFixedLowAssignmentBase

/-! Independent swaps of the two linear factors in each quadratic
produce four literal factor-slot assignments. A rank-three common
factor bank fixes a projective chart for each assignment. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial M3Atoms
open scoped Matrix BigOperators
variable {K X J:Type*} [Field K] [Fintype X]

theorem four_pencil_degree_two_assignment
    (f:J→Fin 3→PolyLine K X) (j0:J)
    (hHom:∀j k,(f j k).IsHomogeneous 1)
    (h0:∀j,fourPencil0 (f j)≠0) (h1:∀j,fourPencil1 (f j)≠0)
    (p q:PolyLine K X) (g:J→PolyLine K X)
    (hg:∀j,g j≠0) (hGh:∀j,(g j).IsHomogeneous 0)
    (he0:∀j,fourPencil0 (f j)=g j*p) (he1:∀j,fourPencil1 (f j)=g j*q):
    (∃L:Submodule K (PolyLine K X),Module.finrank K L≤2∧∀j k,f j k∈L)∨
      (∃t:J→Fin 2×Fin 2,∀i j,t i=t j→∃z:K,∀k,f j k=z • f i k) := by
  let v:=fun j=>confluentFourFrame (f j 0) (f j 1) (f j 2)
  let P:=v j0
  let gamma:J→K:=fun j=>(g j).coeff 0
  have hC(j:J):g j=C (gamma j):=totalDegree_eq_zero_iff_eq_C.mp ((hGh j).totalDegree (hg j))
  have hNZ(j:J):gamma j≠0:=by intro hz;exact hg j (by rw [hC,hz,map_zero])
  have h0'(j:J):v j 0≠0∧v j 1≠0:=mul_ne_zero_iff.mp (h0 j)
  have h1'(j:J):v j 2≠0∧v j 3≠0:=mul_ne_zero_iff.mp (h1 j)
  have hVh(j:J)(k:Fin 4):(v j k).IsHomogeneous 1:=by
    fin_cases k <;> first | exact hHom j 1 | exact (hHom j 0).sub (hHom j 2) | exact hHom j 2 | exact (hHom j 0).sub (hHom j 1)
  have hRatio0(j:J):v j 0*v j 1=C (gamma j/gamma j0)*P 0*P 1:=by
    rw [mul_assoc]
    change fourPencil0 (f j)=C (gamma j/gamma j0)*(fourPencil0 (f j0))
    rw [he0,he0,hC,hC,←mul_assoc,←map_mul,div_mul_cancel₀ _ (hNZ j0)]
  have hRatio1(j:J):v j 2*v j 3=C (gamma j/gamma j0)*P 2*P 3:=by
    rw [mul_assoc]
    change fourPencil1 (f j)=C (gamma j/gamma j0)*(fourPencil1 (f j0))
    rw [he1,he1,hC,hC,←mul_assoc,←map_mul,div_mul_cancel₀ _ (hNZ j0)]
  have hx(j:J):∃ (s:Fin 2×Fin 2)(c:Fin 4→K), (∀l,c l≠0)∧∀l,v j l=c l • P (fourSwap s l):=by
    have hA:=linear_product_matching (v j 0) (v j 1) (P 0) (P 1) (h0' j).1 (h0' j).2 (h0' j0).1 (h0' j0).2
      (hVh j 0) (hVh j 1) (hVh j0 0) (hVh j0 1) _ (div_ne_zero (hNZ j) (hNZ j0)) (hRatio0 j)
    have hB:=linear_product_matching (v j 2) (v j 3) (P 2) (P 3) (h1' j).1 (h1' j).2 (h1' j0).1 (h1' j0).2
      (hVh j 2) (hVh j 3) (hVh j0 2) (hVh j0 3) _ (div_ne_zero (hNZ j) (hNZ j0)) (hRatio1 j)
    rcases hA with ⟨a,b,ha,hb,h0,h1⟩|⟨a,b,ha,hb,h0,h1⟩ <;>
      rcases hB with ⟨c,d,hc,hd,h2,h3⟩|⟨c,d,hc,hd,h2,h3⟩
    · refine ⟨(0,0),![a,b,c,d],?_,?_⟩
      · intro i
        fin_cases i <;> assumption
      · intro i
        fin_cases i
        · change v j 0=a • P 0
          simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h0
        · change v j 1=b • P 1
          simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h1
        · change v j 2=c • P 2
          simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h2
        · change v j 3=d • P 3
          simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h3
    · refine ⟨(0,1),![a,b,c,d],?_,?_⟩
      · intro i
        fin_cases i <;> assumption
      · intro i
        fin_cases i
        · change v j 0=a • P 0
          simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h0
        · change v j 1=b • P 1
          simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h1
        · change v j 2=c • P 3
          simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h2
        · change v j 3=d • P 2
          simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h3
    · refine ⟨(1,0),![a,b,c,d],?_,?_⟩
      · intro i
        fin_cases i <;> assumption
      · intro i
        fin_cases i
        · change v j 0=a • P 1
          simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h0
        · change v j 1=b • P 0
          simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h1
        · change v j 2=c • P 2
          simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h2
        · change v j 3=d • P 3
          simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h3
    · refine ⟨(1,1),![a,b,c,d],?_,?_⟩
      · intro i
        fin_cases i <;> assumption
      · intro i
        fin_cases i
        · change v j 0=a • P 1
          simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h0
        · change v j 1=b • P 0
          simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h1
        · change v j 2=c • P 3
          simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h2
        · change v j 3=d • P 2
          simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h3
  choose tag c hc using hx
  have hRank:Module.finrank K (Submodule.span K (Set.range P))≤3:=by
    let L:=Submodule.span K (Set.range (f j0))
    letI : Module.Finite K L:=Module.Finite.span_of_finite K (Set.finite_range (f j0))
    have hPL:Submodule.span K (Set.range P)≤L:=by
      apply Submodule.span_le.mpr
      rintro x ⟨l,rfl⟩
      have h(k:Fin 3):f j0 k∈L:=Submodule.subset_span ⟨k,rfl⟩
      fin_cases l <;> first | exact h 1 | exact L.sub_mem (h 0) (h 2) | exact h 2 | exact L.sub_mem (h 0) (h 1)
    exact (Submodule.finrank_mono hPL).trans (finrank_range_le_card (R:=K) (f j0) |>.trans_eq (by decide))
  exact four_factor_assignment_dichotomy f P hRank tag c (fun j=>(hc j).1) (fun j=>(hc j).2)

set_option pp.fullNames true
#print axioms four_pencil_degree_two_assignment
end M3Integration
