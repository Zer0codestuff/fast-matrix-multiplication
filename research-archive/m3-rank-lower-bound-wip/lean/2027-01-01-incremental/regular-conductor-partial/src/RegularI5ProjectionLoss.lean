import RegularI5ProjectedResponseExact
/-! Six pure-special matrix coordinates occur independently in the
retained span. Consequently every decrease of the full retained
span rank decreases the projected-bank rank by the same amount. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.projected_bank_loss_exact_six
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {X Y:Matrix (Fin 3) (Fin 3) K} (c:RegularResponseRows h eta z X Y)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (axes:Fin 2→Fin 3) (j:Fin 3)
    (hcover:∀ p:Fin 3,p=j∨∃ i,axes i=p) (haxes:∀ p,axes p≠j)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec j) wf).val=Matrix.vecMulVec (unitVec j) c.f)
    (hg:(PartialRep T eta G hB (unitVec j) wg).val=Matrix.vecMulVec (unitVec j) c.g)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hzero:∀ (w:partialSecondConductor T eta G) i,i∉G→T.beta (PartialRep T eta G hB (unitVec j) w).val i=0):
    Module.finrank K (partialSecondSpanMap T eta G).range=
      Module.finrank K ((partialSecondSpanMap T eta G).range.map (responseDropPair axes wf wg))+6:=by
  let L:=(partialSecondSpanMap T eta G).range
  let D:=(responseDropPair (K:=K) axes wf wg).domRestrict L
  let P:=(responseSpecialPair (K:=K) j wf wg).domRestrict L
  let k:=unitVec (K:=K) j
  let x:=partialSecondResponse T eta G hB k c.theta0
  let y:=partialSecondResponse T eta G hB k c.theta1
  have hxf:x wf=k:=by change (PartialRep T eta G hB k wf).val.mulVec c.theta0=_;rw [hf,Matrix.vecMulVec_mulVec,c.hf0,op_smul_eq_smul,one_smul]
  have hxg:x wg=0:=by change (PartialRep T eta G hB k wg).val.mulVec c.theta0=_;rw [hg,Matrix.vecMulVec_mulVec,c.hg0,op_smul_eq_smul,zero_smul]
  have hyf:y wf=0:=by change (PartialRep T eta G hB k wf).val.mulVec c.theta1=_;rw [hf,Matrix.vecMulVec_mulVec,c.hf1,op_smul_eq_smul,zero_smul]
  have hyg:y wg=k:=by change (PartialRep T eta G hB k wg).val.mulVec c.theta1=_;rw [hg,Matrix.vecMulVec_mulVec,c.hg1,op_smul_eq_smul,one_smul]
  have hx(v:Fin 3→K):outerResponse v x∈L:=partial_native_outer_mem h eta G hB k v c.theta0 (fun w i hi=>by rw [hzero w i hi,mul_zero])
  have hy(v:Fin 3→K):outerResponse v y∈L:=partial_native_outer_mem h eta G hB k v c.theta1 (fun w i hi=>by rw [hzero w i hi,mul_zero])
  have hdx(v:Fin 3→K):⟨outerResponse v x,hx v⟩∈D.ker:=by
    apply LinearMap.mem_ker.mpr
    ext p q
    fin_cases q
    · change (x wf (axes p.1))*v p.2=0
      rw [hxf];simp [k,unitVec,Pi.single_apply,haxes p.1]
    · change (x wg (axes p.1))*v p.2=0
      rw [hxg];simp
  have hdy(v:Fin 3→K):⟨outerResponse v y,hy v⟩∈D.ker:=by
    apply LinearMap.mem_ker.mpr
    ext p q
    fin_cases q
    · change (y wf (axes p.1))*v p.2=0
      rw [hyf];simp
    · change (y wg (axes p.1))*v p.2=0
      rw [hyg];simp [k,unitVec,Pi.single_apply,haxes p.1]
  have hs:Function.Surjective (P.domRestrict D.ker):=by
    intro M
    let v:Fin 3→K:=fun p=>M p 0
    let w:Fin 3→K:=fun p=>M p 1
    refine ⟨⟨⟨outerResponse v x,hx v⟩+⟨outerResponse w y,hy w⟩,D.ker.add_mem (hdx v) (hdy w)⟩,?_⟩
    ext p q
    fin_cases q
    · change (x wf j)*v p+(y wf j)*w p=M p 0
      rw [hxf,hyf];simp [k,unitVec,Pi.single_apply,v]
    · change (x wg j)*v p+(y wg j)*w p=M p 1
      rw [hxg,hyg];simp [k,unitVec,Pi.single_apply,w]
  have hl:=LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_matrix,Fintype.card_fin,Fintype.card_fin,Module.finrank_self,mul_one] at hl
  change 6≤Module.finrank K D.ker at hl
  letI : Module.Free K L:=Module.Free.of_divisionRing K L
  have hdim:=LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=L) (V₂:=Matrix (Fin 2×Fin 3) (Fin 2) K) D
  rw [LinearMap.range_domRestrict] at hdim
  have hu:=response_drop_frame_rank_budget L axes j wf wg hcover hframe
  change Module.finrank K L≤Module.finrank K (L.map (responseDropPair axes wf wg))+6 at hu
  change Module.finrank K (L.map (responseDropPair axes wf wg))+Module.finrank K D.ker=Module.finrank K L at hdim
  change Module.finrank K L=Module.finrank K (L.map (responseDropPair axes wf wg))+6
  omega

#print axioms RegularResponseRows.projected_bank_loss_exact_six
end M3Atoms
