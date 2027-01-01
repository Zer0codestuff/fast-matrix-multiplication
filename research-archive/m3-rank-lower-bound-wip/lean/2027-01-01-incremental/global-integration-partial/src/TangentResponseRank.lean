import TangentWeightedDyads

/-! Exact dimension consequence of the tangent separation lemma.
The no-quadric hypothesis is kept explicit until the universal
generic no-conic theorem and physical response gauge are linked. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K I:Type*} [Field K] [Fintype I]

def tangentCoeffLin (lambda:I→K) (a b:I→Fin 3→K) : MatThree K→ₗ[K](I→K) where
  toFun T i:=lambda i*frobToDual T (Matrix.vecMulVec (a i) (b i))
  map_add' T Q:=by funext i;simp [map_add,LinearMap.add_apply,mul_add]
  map_smul' c T:=by funext i;simp [map_smul,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul];ring

theorem square_tangent_coeff_rank
    (L:Submodule K (MatThree K)) (hL:alternatingThreeBank (K:=K)≤L)
    (lambda:I→K) (hlambda:∀ i,lambda i≠0) (b:I→Fin 3→K)
    (hNoQuad:∀ T:MatThree K,(∀ i,frobToDual T (Matrix.vecMulVec (b i) (b i))=0)→T∈alternatingThreeBank) :
    Module.finrank K ((tangentCoeffLin lambda b b).domRestrict L).range+3=Module.finrank K L := by
  let f:L→ₗ[K](I→K):=(tangentCoeffLin lambda b b).domRestrict L
  let M:=alternatingThreeBank (K:=K)
  let e:f.ker≃ₗ[K]M :=
    { toFun := fun X=>⟨X.val.val,hNoQuad X.val.val (fun i=>by
        have h:=congrFun (LinearMap.mem_ker.mp X.property) i
        change lambda i*frobToDual X.val.val (Matrix.vecMulVec (b i) (b i))=0 at h
        exact (mul_eq_zero.mp h).resolve_left (hlambda i))⟩
      invFun := fun X=>⟨⟨X.val,hL X.property⟩,by
        apply LinearMap.mem_ker.mpr
        funext i
        change lambda i*frobToDual X.val (Matrix.vecMulVec (b i) (b i))=0
        rw [alternatingThree_square_zero X.val X.property,mul_zero]⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }
  have h:=f.finrank_range_add_finrank_ker
  rw [e.finrank_eq,show Module.finrank K M=3 from alternatingThreeBank_finrank] at h
  exact h

theorem tangent_coeff_rank_contradiction
    (L:Submodule K (MatThree K)) (hL:alternatingThreeBank (K:=K)≤L)
    (e:Nat) (he:Module.finrank K L+e=9) (he4:4≤e)
    (R:Submodule K (I→K)) (hR:Module.finrank K R+2*e≤12)
    (lambda:I→K) (hlambda:∀ i,lambda i≠0) (b c:I→Fin 3→K)
    (hNoQuad:∀ T:MatThree K,(∀ i,frobToDual T (Matrix.vecMulVec (b i) (b i))=0)→T∈alternatingThreeBank)
    (hf:((tangentCoeffLin lambda b b).domRestrict L).range≤R)
    (hg:((tangentCoeffLin lambda b c).domRestrict (alternatingThreeBank (K:=K))).range≤R)
    (hSep:∀ T∈alternatingThreeBank (K:=K),∀ Q:MatThree K,
      (∀ i,lambda i*frobToDual T (Matrix.vecMulVec (b i) (c i))=
        lambda i*frobToDual Q (Matrix.vecMulVec (b i) (b i)))→T=0) : False := by
  let f:L→ₗ[K](I→K):=(tangentCoeffLin lambda b b).domRestrict L
  let M:=alternatingThreeBank (K:=K)
  let g:M→ₗ[K](I→K):=(tangentCoeffLin lambda b c).domRestrict M
  have hfr:Module.finrank K f.range+3=Module.finrank K L:=square_tangent_coeff_rank L hL lambda hlambda b hNoQuad
  have hgi:Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro T hT
    apply Subtype.ext
    apply hSep T.val T.property 0
    intro i
    have hh:=congrFun (LinearMap.mem_ker.mp hT) i
    change lambda i*frobToDual T.val (Matrix.vecMulVec (b i) (c i))=0 at hh
    simpa using hh
  have hgr:Module.finrank K g.range=3:=by rw [LinearMap.finrank_range_of_inj hgi];exact alternatingThreeBank_finrank
  have hinf:f.range⊓g.range=⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro z hz
    obtain ⟨Q,hQ⟩:=hz.1
    obtain ⟨T,hT⟩:=hz.2
    have he:T.val=0:=hSep T.val T.property Q.val (fun i=>(congrFun (hT.trans hQ.symm) i))
    have hT0:T=0:=Subtype.ext he
    rw [hT0,map_zero] at hT
    exact hT.symm
  have hs:=Submodule.finrank_sup_add_finrank_inf_eq f.range g.range
  rw [hinf,finrank_bot,hgr,add_zero] at hs
  have hle:Module.finrank K ↥(f.range⊔g.range)≤Module.finrank K R:=Submodule.finrank_mono (sup_le hf hg)
  omega

set_option pp.fullNames true
#print axioms tangentCoeffLin
#print axioms square_tangent_coeff_rank
#print axioms tangent_coeff_rank_contradiction
end M3Integration
