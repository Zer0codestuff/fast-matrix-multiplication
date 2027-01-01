import PointComplementDim
import CriticalMaskSets

/-! Capacity in the full native pointbank plus a projected quotient
space. A two-dimensional quotient gives fullpoint5 cap8; a
three-dimensional quotient gives fullpoint6 cap10. The transpose
rotation moves the first physical bank to the exact row-capacity
interface. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter M3Integration
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "TTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem topTwoRows_space_capacity {T:TTape} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (G:Finset I) (d:Fin 2)
    (hproj:Module.finrank K (labelSpan (K:=K) (fun i=>topTwoRows (T.U i)) G)≤d.val+2):
    G.card≤8+2*d.val:=by
  classical
  let H:Submodule K (Mat3 K):=(topTwoRows (K:=K)).ker
  let E:=H⊔labelSpan (K:=K) T.U G
  let tr:Mat3 K≃ₗ[K]Mat3 K:=Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K
  let M:=E.map tr.toLinearMap
  have hdim:Module.finrank K E≤d.val+5:=by
    have he:=span_plus_kernel_dim (topTwoRows (K:=K)) T.U G
    change Module.finrank K E=Module.finrank K H+_ at he
    rw [show Module.finrank K H=3 from topTwoRows_ker_dim] at he
    omega
  have hM:Module.finrank K M≤d.val+5:=by
    rw [←(Submodule.equivMapOfInjective _ tr.injective E).finrank_eq]
    exact hdim
  have hrow:rowOnlyBank (P:=Fin 3) (K∙(![0,0,1]:Vec3 K))≤M:=by
    intro B hB
    refine ⟨B.transpose,?_,by change B.transpose.transpose=B;exact Matrix.transpose_transpose B⟩
    apply (le_sup_left : H≤E)
    change B.transpose∈(topTwoRows (K:=K)).ker
    rw [topTwoRows_ker]
    exact hB
  have hmem:∀i∈G,T.reverse.rotate.V i∈M:=by
    intro i hi
    refine ⟨T.U i,?_,rfl⟩
    apply (le_sup_right : labelSpan (K:=K) T.U G≤E)
    exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  fin_cases d
  · have hh:=exact_fullrow_five_capacity h.reverse.rotate hI (![0,0,1]:Vec3 K) e2_ne_vec M hrow (by simpa using hM) G hmem
    simpa using hh
  · have hh:=exact_fullrow_six_capacity T.reverse.rotate h.reverse.rotate hI (![0,0,1]:Vec3 K) e2_ne_vec M hrow (by simpa using hM) G hmem
    simpa using hh

theorem topTwoRows_small_cap {T:TTape} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (G:Finset I) (hproj:Module.finrank K (labelSpan (K:=K) (fun i=>topTwoRows (T.U i)) G)≤2):G.card≤8:=by
  exact topTwoRows_space_capacity h hI G 0 hproj

theorem topTwoRows_ratio_cap {T:TTape} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (G:Finset I) (hproj:Module.finrank K (labelSpan (K:=K) (fun i=>topTwoRows (T.U i)) G)≤3):G.card≤10:=by
  exact topTwoRows_space_capacity h hI G 1 hproj

#print axioms topTwoRows_space_capacity
#print axioms topTwoRows_small_cap
#print axioms topTwoRows_ratio_cap
end M3TwoTriangle
