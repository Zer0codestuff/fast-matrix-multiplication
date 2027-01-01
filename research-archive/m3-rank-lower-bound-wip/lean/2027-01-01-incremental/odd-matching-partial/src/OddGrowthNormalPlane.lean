import OddGrowthFlagPolynomial
import OddPlaneSevenData

/-! The active power-chain rows of the physical plane-seven code lie
in one at-most-two-dimensional literal physical row space. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace OddPlaneSevenData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:Fin 3→K} {J:Finset (Fin 21)} (D:OddPlaneSevenData T r J)

def normRow (i:{i // i∈J}):V:=(D.u i)⁻¹ • wRow T r i

theorem norm_const666 (i j:{i // i∈J}) (he:D.v i/D.u i=D.v j/D.u j):
    D.normRow i=D.normRow j:=by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (D.sep i j he)
  have hU:D.u i=c*D.u j:=by
    rw [D.uEq i,D.uEq j,gamma_outer_wRow,gamma_outer_wRow,←hc,smul_dotProduct,smul_eq_mul]
  funext k
  change (D.u i)⁻¹*wRow T r i k=(D.u j)⁻¹*wRow T r j k
  rw [←hc]
  have hci:c≠0:=by
    intro hz;exact D.uNZ i (by rw [hU,hz,zero_mul])
  rw [hU]
  simp only [Pi.smul_apply,smul_eq_mul]
  field_simp [hci,D.uNZ j] <;> ring

theorem norm_multiplier666 (i:{i // i∈J}) (j:Fin 3):
    D.normRow i j=T.gamma (Matrix.vecMulVec (basisE j) r) i/D.u i:=by
  rw [gamma_outer_wRow]
  change (D.u i)⁻¹*wRow T r i j=dotProduct (wRow T r i) (basisE j)/D.u i
  simp [dotProduct,basisE,div_eq_mul_inv,mul_comm]

noncomputable def tagNorm (a:K):V:=by
  classical
  exact if h:∃i:{i // i∈J},D.v i/D.u i=a then D.normRow (Classical.choose h) else 0

theorem tagNorm_eq666 (i:{i // i∈J}):D.tagNorm (D.v i/D.u i)=D.normRow i:=by
  classical
  unfold tagNorm
  split_ifs with h
  · exact D.norm_const666 _ _ (Classical.choose_spec h)
  · exact (h ⟨i,rfl⟩).elim

set_option maxHeartbeats 600000 in
theorem active_normals_plane666
    (F:GrowthFlag (probeCode T r J D.x) (exteriorRelations T J) (fun i=>D.v i/D.u i))
    (hl:F.d+2≤F.activeValues.card):
    ∃b c:V,∀i:{i // i∈J},D.v i/D.u i∈F.activeValues→D.normRow i∈Submodule.span K ({b,c}:Set V):=by
  classical
  let t:({i // i∈J}→K):=fun i=>D.v i/D.u i
  have ha (j:Fin 3):∃b c:K,∀a∈F.activeValues,D.tagNorm a j=b+c*a:=by
    let y:({i // i∈J}→K):=fun i=>D.normRow i j
    let z:K→K:=fun a=>D.tagNorm a j
    have hy:∀v∈probeCode T r J D.x,y*v∈exteriorRelations T J:=by
      intro v hv
      apply D.multiplier (basisE j)
      refine ⟨v,hv,?_⟩
      funext i
      change T.gamma (Matrix.vecMulVec (basisE j) r) i/D.u i*v i=y i*v i
      rw [←D.norm_multiplier666]
    have hz:∀i,y i=z (t i):=fun i=>congrFun (D.tagNorm_eq666 i).symm j
    exact F.affine_multiplier_of_large_active y z hy hz hl
  choose b c hbc using ha
  refine ⟨b,c,fun i hi=>?_⟩
  apply Submodule.mem_span_pair.mpr
  refine ⟨1,t i,?_⟩
  funext j
  have he:=hbc j _ hi
  rw [D.tagNorm_eq666 i] at he
  change 1*b j+t i*c j=D.normRow i j
  rw [one_mul,mul_comm (t i),he]

end OddPlaneSevenData

#print axioms OddPlaneSevenData.norm_const666
#print axioms OddPlaneSevenData.norm_multiplier666
#print axioms OddPlaneSevenData.active_normals_plane666
end M3Odd222
