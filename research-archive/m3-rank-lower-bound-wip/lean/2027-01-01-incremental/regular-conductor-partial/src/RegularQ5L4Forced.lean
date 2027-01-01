import RegularJordanRulingTerminal
import RegularSemiBinaryTerminal
/-! In either exact four-omitted q5 chart, the projected dyad rank
must be four. Every smaller rank has a fully native contradiction:
regular normal via finite cross specialization and group moments,
singular normal via station-only binary response. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.semi_q5_I4_projected_rank_four
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta}
    (c : RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4) (G:Finset I) (hG:(Gᶜ).card=4)
    (hB:Function.Injective (partialBetaLin T G)) (a s:Fin 3→K) (ha:a≠0) (hs:s≠0) (ha2:a 2=0)
    (hcompat:PartialCompatModulo h eta G hB a)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ) (hcap:EvalPointCapacity T eta)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec 2) wf).val=Matrix.vecMulVec (unitVec 2) c.f)
    (hg:(PartialRep T eta G hB (unitVec 2) wg).val=Matrix.vecMulVec (unitVec 2) c.g)
    (hzero:∀ (w : partialSecondConductor T eta G) i,i∉G→T.beta (PartialRep T eta G hB (unitVec 2) w).val i=0)
    (hV:∀ i∉G,(T.V i).mulVec (unitVec 2)=0)
    (hgen:FixedResponderMomentGeneric T eta a (unitVec 2)) (hm:∀ i∈G,T.maskLin eta (unitVec 2) i≠0)
    (hCross:FixedCrossRankGeneric T eta a (unitVec 2)) (hIgen:InactiveColumnGeneric T.V eta)
    (hnz : ∀ u : Fin 3→K,u≠0→∀ B : Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hL:Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg))≤4) :
    Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg))=4:=by
  by_contra hn
  have hL3:Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg))≤3:=by omega
  obtain ⟨R⟩:=c.q5_I4_projected_ruling_witness heta G hG hB a s (unitVec 2) ha hs (unitVec_nonzero 2) h3 hsub hcap wf wg hf hg hzero hV hgen hm hCross hIgen hnz semiAxes
    (by intro j;fin_cases j <;> simp [semiAxes,unitVec]) hL3
  exact c.semi_binary_response_impossible heta he G hB _ R.hi a ha ha2 hcompat R.hdet

theorem RegularResponseRows.jordan_q5_I4_projected_rank_four
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta}
    (c : RegularResponseRows h eta z 1 rankOneJordanUnit)
    (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4) (G:Finset I) (hG:(Gᶜ).card=4)
    (hB:Function.Injective (partialBetaLin T G)) (a s:Fin 3→K) (ha:a≠0) (hs:s≠0) (ha0:a 0=0) (ha2:a 2≠0)
    (hcompat:PartialCompatModulo h eta G hB a)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ) (hcap:EvalPointCapacity T eta)
    (wg:partialSecondConductor T eta G)
    (hg:(PartialRep T eta G hB (unitVec 0) wg).val=Matrix.vecMulVec (unitVec 0) c.g)
    (hzero:∀ (w : partialSecondConductor T eta G) i,i∉G→T.beta (PartialRep T eta G hB (unitVec 0) w).val i=0)
    (hV:∀ i∉G,(T.V i).mulVec (unitVec 0)=0)
    (hgen:FixedResponderMomentGeneric T eta a (unitVec 0)) (hm:∀ i∈G,T.maskLin eta (unitVec 0) i≠0)
    (hCross:FixedCrossRankGeneric T eta a (unitVec 0)) (hIgen:InactiveColumnGeneric T.V eta)
    (hnz : ∀ u : Fin 3→K,u≠0→∀ B : Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•restrictedSecondWord T eta G z+y•wg)
    (hq:Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=5)
    (hL:Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G (restrictedSecondWord T eta G z) wg))≤4) :
    Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G (restrictedSecondWord T eta G z) wg))=4:=by
  by_contra hn
  have hL3:Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G (restrictedSecondWord T eta G z) wg))≤3:=by omega
  obtain ⟨R⟩:=c.q5_I4_projected_ruling_witness heta G hG hB a s (unitVec 0) ha hs (unitVec_nonzero 0) h3 hsub hcap (restrictedSecondWord T eta G z) wg (c.jordan_original_special_point G hB) hg hzero hV hgen hm hCross hIgen hnz jordanAxes
    (by intro j;fin_cases j <;> simp [jordanAxes,unitVec]) hL3
  exact c.jordan_ruling_terminal heta he G hG hB a s ha hs ha0 ha2 hcompat h3 hsub hcap wg hg hV hgen hm hframe hq R

#print axioms RegularResponseRows.semi_q5_I4_projected_rank_four
#print axioms RegularResponseRows.jordan_q5_I4_projected_rank_four
end M3Atoms
