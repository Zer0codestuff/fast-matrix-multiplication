import RestrictedGroupCost
import RationalNativeQuartic
import NormalDoubleResponse

/-! Exact quartic coefficients are one fixed output-test functional
per projective evaluation group. The resulting literal pair
compression cost is at least fourteen over the source field. -/
noncomputable section
namespace M3Integration
open Classical
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor Module
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

theorem native_quartic_group_cost {n:Nat}
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I)
    (h:T.BrentExact) (C:Fin 5→MatThree F) (hCI:LinearIndependent F C)
    (g:I→Fin n) (w:I→F) (t:Fin n→F)
    (hC:∀ p,T.gamma (C p)=conicWord g w t p):
    14≤∑ j:Fin n,heldPairCost T.U T.V (activeGroup g w j) := by
  let E:=Submodule.span F (Set.range C)
  have h5:Module.finrank F E=5:=by
    change Module.finrank F (Submodule.span F (Set.range C))=5
    rw [finrank_span_eq_card hCI,Fintype.card_fin]
  -- Use an active representative, dividing its output factor by
  -- the nonzero coefficient. Empty groups can simply take zero.
  let W':Fin n→MatThree F:=fun j=>if h:∃i:I,g i=j∧w i≠0 then
    (w (Classical.choose h))⁻¹ • T.W (Classical.choose h) else 0
  have hW(j:Fin n)(k:Fin 5)(hj:∃i:I,g i=j∧w i≠0):
      tracePairLin (C k) (W' j)=t j^k.val:=by
    rw [show W' j=(w (Classical.choose hj))⁻¹ • T.W (Classical.choose hj) by simp [W',hj],map_smul]
    change (w (Classical.choose hj))⁻¹ * T.gamma (C k) (Classical.choose hj)=_
    rw [hC]
    have he:=Classical.choose_spec hj
    change (w (Classical.choose hj))⁻¹*(w (Classical.choose hj)*t (g (Classical.choose hj))^k.val)=_
    rw [he.1,←mul_assoc,inv_mul_cancel₀ he.2,one_mul]
  have hG:∀ D∈E,∀i,T.gamma D i=w i*tracePairLin D (W' (g i)):=by
    intro D hD
    induction hD using Submodule.span_induction with
    | mem D hD =>
      obtain ⟨k,rfl⟩:=hD
      intro i
      by_cases hw:w i=0
      · simp [hC,conicWord,hw]
      · rw [hW (g i) k ⟨i,rfl,hw⟩,hC]
        rfl
    | zero =>
      intro i
      change T.gammaLin 0 i=w i*(tracePairMap (K:=F) 0) (W' (g i))
      rw [map_zero,map_zero]
      simp
    | add D D' hD hD' h1 h2 =>
      intro i
      change T.gammaLin (D+D') i=_
      have htr:tracePairLin (D+D') (W' (g i))=
          tracePairLin D (W' (g i))+tracePairLin D' (W' (g i)) :=
        congrArg (fun f:MatThree F→ₗ[F]F=>f (W' (g i))) (map_add (tracePairMap (K:=F)) D D')
      rw [map_add,Pi.add_apply,MatrixTape.gammaLin_apply,MatrixTape.gammaLin_apply,htr,h1,h2,mul_add]
    | smul a D hD h1 =>
      intro i
      change T.gammaLin (a • D) i=_
      have htr:tracePairLin (a • D) (W' (g i))=
          a*tracePairLin D (W' (g i)) :=
        congrArg (fun f:MatThree F→ₗ[F]F=>f (W' (g i))) (map_smul (tracePairMap (K:=F)) a D)
      rw [map_smul,Pi.smul_apply,smul_eq_mul,MatrixTape.gammaLin_apply,htr,h1]
      ring
  have hE:OutputRestrictedExact T E:=by
    intro D _ p q r s
    exact h.slice D p q r s
  exact restricted_group_cost_bound T E hE h5 g w W' hG

set_option pp.fullNames true
#print axioms native_quartic_group_cost
end M3Integration
