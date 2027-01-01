import BinaryPencilGauge
/-! A rank-one binary trace normal permits simultaneous row/column
gauges with one literal missing corner in every coefficient matrix. -/
open scoped BigOperators Matrix
namespace M3Foundation
variable {K:Type*} [Field K]

theorem binary_rankone_normal_missing_corner
    (L:Submodule K (BinMat K)) (N:BinMat K)
    (hN:N∈traceAnnihilator L) (hN0:N≠0) (hN1:N.rank≤1) :
    ∃ G H:BinMat K,G.det≠0∧H.det≠0∧∀ A∈L,(G*A*H) 1 1=0 := by
  classical
  obtain ⟨a,b,ha,hb,hNshape⟩:=exists_nonzero_outer_of_rank_le_one N hN0 hN1
  let G:BinMat K:=if b 0≠0 then !![0,1;b 0,b 1] else !![1,0;b 0,b 1]
  let H:BinMat K:=if a 0≠0 then !![0,a 0;1,a 1] else !![1,a 0;0,a 1]
  have hG:G.det≠0:=by
    by_cases h0:b 0≠0
    · simp [G,h0,Matrix.det_fin_two]
    · have h1:b 1≠0:=by
        intro he;apply hb;funext i;fin_cases i <;> simp_all
      simp [G,not_ne_iff.mp h0,h1,Matrix.det_fin_two]
  have hH:H.det≠0:=by
    by_cases h0:a 0≠0
    · simp [H,h0,Matrix.det_fin_two]
    · have h1:a 1≠0:=by
        intro he;apply ha;funext i;fin_cases i <;> simp_all
      simp [H,not_ne_iff.mp h0,h1,Matrix.det_fin_two]
  have hGr (i:Fin 2):G 1 i=b i:=by by_cases h0:b 0=0 <;> fin_cases i <;> simp [G,h0]
  have hHc (i:Fin 2):H i 1=a i:=by by_cases h0:a 0=0 <;> fin_cases i <;> simp [H,h0]
  refine ⟨G,H,hG,hH,fun A hA=>?_⟩
  have hh:=(mem_traceAnnihilator_iff L N).mp hN A hA
  rw [hNshape] at hh
  change (∑ i:Fin 2,∑ j:Fin 2,A i j*(a j*b i))=0 at hh
  simp [Matrix.mul_apply,Fin.sum_univ_two,hGr,hHc] at hh ⊢
  linear_combination hh

#print axioms binary_rankone_normal_missing_corner
end M3Foundation
