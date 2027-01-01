import TwoTriangleProductCodes

/-! The physical coefficient word space equals the dot annihilator of
the literal relation space, by the nondegenerate trace pairing. This
is the full response space, not a generic rank approximation. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
local notation "RTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 10)

theorem betaLin_bank_dual (T:RTape):
    dotLin.comp T.betaLin=(bankMap (K:=K) T.V).dualMap.comp traceLinearMap:=by
  apply LinearMap.ext
  intro B
  apply LinearMap.ext
  intro a
  change dotProduct (fun i:Fin 10=>T.beta B i) a =
    tracePairLin B (∑ i:Fin 10,a i • T.V i)
  rw [map_sum]
  simp only [dotProduct,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  change tracePairLin B (T.V i)*a i=a i*tracePairLin B (T.V i)
  ring

theorem betaLin_finrank (T:RTape):
    Module.finrank K T.betaLin.range=Module.finrank K (bankSpan T.V):=by
  have he:=congrArg LinearMap.range (betaLin_bank_dual T)
  rw [LinearMap.range_comp,LinearMap.range_comp,
    LinearMap.range_eq_top.mpr traceLinearMap_surjective,Submodule.map_top] at he
  have hi:=(Submodule.equivMapOfInjective _ dotLin_injective T.betaLin.range).finrank_eq
  rw [he,LinearMap.finrank_range_dualMap_eq_finrank_range,bankMap_range] at hi
  exact hi

theorem betaLin_range_in_annihilator (T:RTape):T.betaLin.range≤laneAnnihilator (relationSpace T.V):=by
  intro w hw
  obtain ⟨B,rfl⟩:=hw
  apply (Submodule.mem_dualAnnihilator (dotLin (T.betaLin B))).mpr
  intro d hd
  change dotProduct (T.betaLin B) d=0
  have he:=LinearMap.congr_fun (LinearMap.congr_fun (betaLin_bank_dual T) B) d
  change dotProduct (T.betaLin B) d=tracePairLin B ((bankMap (K:=K) T.V) d) at he
  have hzero:(bankMap (K:=K) T.V) d=0:=LinearMap.mem_ker.mp hd
  rw [he,hzero,map_zero]

theorem betaLin_range_annihilator (T:RTape):
    T.betaLin.range=laneAnnihilator (relationSpace T.V):=by
  apply Submodule.eq_of_le_of_finrank_le (betaLin_range_in_annihilator T)
  have he:=laneAnnihilator_finrank (relationSpace T.V)
  have hk:=LinearMap.finrank_range_add_finrank_ker (bankMap (K:=K) T.V)
  rw [Fintype.card_fin] at he
  rw [bankMap_range,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hk
  rw [betaLin_finrank]
  change Module.finrank K (laneAnnihilator (relationSpace T.V))≤
    Module.finrank K (Submodule.span K (Set.range T.V))
  change Module.finrank K (laneAnnihilator (relationSpace T.V))+
    Module.finrank K (bankMap (K:=K) T.V).ker=10 at he
  omega

theorem betaLin_ker_two (T:RTape) (hV:bankSpan T.V=ESeven):
    Module.finrank K T.betaLin.ker=2:=by
  have he:=LinearMap.finrank_range_add_finrank_ker T.betaLin
  rw [betaLin_finrank,hV,embedSeven_rank,Module.finrank_matrix,
      Fintype.card_fin,Module.finrank_self,mul_one] at he
  omega

#print axioms betaLin_finrank
#print axioms betaLin_range_annihilator
#print axioms betaLin_ker_two
end M3TwoTriangle
