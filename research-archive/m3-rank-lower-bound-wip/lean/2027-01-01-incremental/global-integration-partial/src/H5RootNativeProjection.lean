import H5RootSupportRelease
import AllFieldFrobBasics
import MovingHankelPhysicalNormal

/-! Native rank-one root response has at least two independent
outputs after annihilating the ordinary V bank, provided that bank
meets the native full rowbank in dimension ≤1. The proof uses
Frobenius duality and no exact-equality rank assumptions. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor
variable {F:Type*} [Field F]

def rootRowBankLin (s:Fin 3→F):(Fin 3→F)→ₗ[F]MatThree F where
  toFun x:=Matrix.vecMulVec x s
  map_add' x y:=by ext i j;simp [Matrix.vecMulVec_apply,Pi.add_apply,add_mul]
  map_smul' c x:=by ext i j;simp [Matrix.vecMulVec_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

def rootColumnBankLin (a:Fin 3→F):(Fin 3→F)→ₗ[F]MatThree F where
  toFun x:=Matrix.vecMulVec a x
  map_add' x y:=by ext i j;simp [Matrix.vecMulVec_apply,Pi.add_apply,mul_add]
  map_smul' c x:=by ext i j;simp [Matrix.vecMulVec_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm]

theorem rootRowBankLin_injective (s:Fin 3→F) (hs:s≠0):Function.Injective (rootRowBankLin s) := by
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hs
  intro x y he
  funext i
  have hh:=congrFun (congrFun he i) j
  change x i*s j=y i*s j at hh
  exact mul_right_cancel₀ hj hh

theorem root_frob_symm (M N:MatThree F):frobToDual M N=frobToDual N M:=by
  rw [frobToDual_apply_all,frobToDual_apply_all]
  simp [mul_comm]

theorem root_frob_double (S:Submodule F (MatThree F)) :frobNormalBank (frobNormalBank S)=S := by
  apply le_antisymm
  · intro X hX
    by_contra hn
    obtain ⟨f,hf,hker⟩:=Submodule.exists_le_ker_of_notMem hn
    obtain ⟨T,hT⟩:=frobToDual_surjective_all f
    have hmem:T∈frobNormalBank S:=by
      apply (mem_frobNormalBank_all S T).mpr
      intro D hD
      rw [hT]
      exact LinearMap.mem_ker.mp (hker hD)
    have he: frobToDual X T=0:=(mem_frobNormalBank_all _ _).mp hX T hmem
    rw [root_frob_symm,hT] at he
    exact hf he
  · intro X hX
    apply (mem_frobNormalBank_all _ _).mpr
    intro T hT
    rw [root_frob_symm]
    exact (mem_frobNormalBank_all _ _).mp hT X hX

theorem frob_rowbank_dot (M:MatThree F) (s x:Fin 3→F):
    frobToDual (rootRowBankLin s x) M=dotProduct x (M.mulVec s) := by
  rw [frobToDual_apply_all]
  simp only [rootRowBankLin,LinearMap.coe_mk,AddHom.coe_mk,Matrix.vecMulVec_apply,dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem root_native_annihilator_row_rank
    (S:Submodule F (MatThree F)) (s:Fin 3→F) (hs:s≠0)
    (hMeet:Module.finrank F (S⊓(rootRowBankLin s).range:Submodule F (MatThree F))≤1):
    2≤Module.finrank F ((frobNormalBank S).map (rightApply s)) := by
  let H:Submodule F (Fin 3→F):=(frobNormalBank S).map (rightApply s)
  let L:=laneAnnihilator H
  have hL:Module.finrank F L+Module.finrank F H=3:=by
    simpa [L,Fintype.card_fin] using laneAnnihilator_finrank H
  have hmap:L.map (rootRowBankLin s)≤S⊓(rootRowBankLin s).range:=by
    rintro X ⟨v,hv,rfl⟩
    refine ⟨?_,⟨v,rfl⟩⟩
    rw [←root_frob_double S]
    apply (mem_frobNormalBank_all _ _).mpr
    intro M hM
    rw [frob_rowbank_dot]
    exact (Submodule.mem_dualAnnihilator (dotLin v)).mp hv _ ⟨M,hM,rfl⟩
  have hd:Module.finrank F (L.map (rootRowBankLin s))=Module.finrank F L:=
    (Submodule.equivMapOfInjective _ (rootRowBankLin_injective s hs) L).finrank_eq.symm
  have hh:=(Submodule.finrank_mono hmap).trans hMeet
  rw [hd] at hh
  change Module.finrank F L≤1 at hh
  change 2≤Module.finrank F H
  omega

theorem root_native_independent_probe_outputs
    {X:Type*} [AddCommGroup X] [Module F X] [Module.Finite F X]
    (S:Submodule F (MatThree F)) (s a:Fin 3→F) (hs:s≠0)
    (pi:MatThree F→ₗ[F]X)
    (hp:Function.Injective (pi.comp (rootColumnBankLin a)))
    (hMeet:Module.finrank F (S⊓(rootRowBankLin s).range:Submodule F (MatThree F))≤1):
    ∃ B:Fin 2→MatThree F,(∀j,(B j).transpose∈frobNormalBank S)∧
      LinearIndependent F (fun j=>pi (Matrix.vecMulVec a s*B j)) := by
  let H:Submodule F (Fin 3→F):=(frobNormalBank S).map (rightApply s)
  have hd:2≤Module.finrank F H:=root_native_annihilator_row_rank S s hs hMeet
  let b:=Module.finBasis F H
  let e:Fin 2↪Fin (Module.finrank F H):=⟨Fin.castLE hd,Fin.castLE_injective hd⟩
  let v:Fin 2→Fin 3→F:=fun j=>(b (e j)).val
  have hv:LinearIndependent F v:=by
    exact (b.linearIndependent.comp e e.injective).map' H.subtype (LinearMap.ker_eq_bot.mpr H.subtype_injective)
  have hex(j:Fin 2):∃M:MatThree F,M∈frobNormalBank S∧M.mulVec s=v j:=(b (e j)).property
  choose M hM hMv using hex
  refine ⟨fun j=>(M j).transpose,fun j=>by simp [hM j],?_⟩
  have he:∀j,pi (Matrix.vecMulVec a s*(M j).transpose)=(pi.comp (rootColumnBankLin a)) (v j):=by
    intro j
    rw [Matrix.vecMulVec_mul,←Matrix.mulVec_transpose,Matrix.transpose_transpose,hMv]
    rfl
  simp_rw [he]
  exact hv.map' _ (LinearMap.ker_eq_bot.mpr hp)

set_option pp.fullNames true
#print axioms rootRowBankLin_injective
#print axioms root_frob_symm
#print axioms root_frob_double
#print axioms frob_rowbank_dot
#print axioms root_native_annihilator_row_rank
#print axioms root_native_independent_probe_outputs
end M3Integration
