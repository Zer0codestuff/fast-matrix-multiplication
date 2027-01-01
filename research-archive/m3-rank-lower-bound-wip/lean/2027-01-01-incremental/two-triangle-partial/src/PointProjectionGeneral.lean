import PointComplementDim

namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I Y:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
local notation "TTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

/-! Arbitrary linear coordinate projection vanishing on the native
physical pointbank, used to avoid unfolding a quotient type during
chart computations. Equality of its kernel with the pointbank is
only needed for the separate capacity/count step. -/
theorem point_projected_native_budget_general {T:TTape} (h:T.BrentExact)
    (G Z:Finset I) (a:Vec3 K) (ha:a≠0) (R:Submodule K (Vec3 K))
    (hs:supported T G (commonColSlice a R)) (π:Mat3 K→ₗ[K]Y)
    (hπ:∀M∈pointBank (Q:=Fin 3) a,π M=0)
    (hli:LinearIndependent K (fun i:{i // i∈Z}=>π (T.U i))):
    Module.finrank K (labelSpan (K:=K) (fun i=>(rowOnlyBank (P:=Fin 3) R).mkQ (T.V i)) (G\Z))+
      3*Module.finrank K R≤(G\Z).card:=by
  classical
  let E:=commonColSlice a R
  obtain ⟨L,hL⟩:=linear_interpolate hli (fun i:{i // i∈Z}=>T.U i.val)
  let F:Mat3 K→ₗ[K]Mat3 K:=LinearMap.id-L.comp π
  have hfix:∀C∈E,∀B:Mat3 K,F (C*B)=C*B:=by
    intro C hC B
    change C*B-L (π (C*B))=C*B
    rw [hπ _ (commonColSlice_output a R C hC B),map_zero,sub_zero]
  have hkill:∀i∈Z,F (T.U i)=0:=by
    intro i hi
    change T.U i-L (π (T.U i))=0
    rw [hL ⟨i,hi⟩,sub_self]
  exact projected_native_exterior_rank_budget h E G Z hs a ha R (fun r hr=>commonColSlice_outer_mem a R r hr) F hfix hkill

#print axioms point_projected_native_budget_general
end M3TwoTriangle
