import RegularBinaryMapPencil
import RegularNativeThreeSimpleFamily
/-! Decompose a rank-two held map into two ordinary simple maps by
its image coordinates. Together with a singular pencil member this
realizes the two-slice 2×2×2 rank≤3 bound without KCF. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor Module
variable {K:Type*} [Field K] [IsAlgClosed K] [Infinite K]

theorem rank_two_map_factor (P:Matrix (Fin 3) (Fin 3) K→ₗ[K]Matrix (Fin 3) (Fin 3) K)
    (hP:Module.finrank K P.range=2):
    ∃ X Y:Fin 2→Matrix (Fin 3) (Fin 3) K,∀ B,P B=∑ j,tracePairLin B (Y j)•X j:=by
  let e:=Module.finBasisOfFinrankEq K P.range hP
  let X:Fin 2→Matrix (Fin 3) (Fin 3) K:=fun j=>(e j).val
  have hY(j:Fin 2):∃ Y:Matrix (Fin 3) (Fin 3) K,∀ B,
      tracePairLin B Y=e.coord j (P.rangeRestrict B):=by
    obtain ⟨Y,hY⟩:=traceDualMap_surjective ((e.coord j).comp P.rangeRestrict)
    refine ⟨Y,fun B=>?_⟩
    rw [tracePairLin_symm]
    exact congrArg (fun M:Module.Dual K (Matrix (Fin 3) (Fin 3) K)=>M B) hY
  choose Y hY using hY
  refine ⟨X,Y,fun B=>?_⟩
  have he:=congrArg Subtype.val (e.sum_repr (P.rangeRestrict B))
  simp only [Submodule.coe_sum,Submodule.coe_smul] at he
  simpa [X,hY,Module.Basis.coord_apply] using he.symm

#print axioms rank_two_map_factor
end M3Atoms
