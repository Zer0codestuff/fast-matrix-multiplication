import RegularI5RightGroupFrame
import RegularI5HalfKernel
/-! The f(theta)=0 quotient response is supported in the first
word column. A binary left selector extracts its fixed literal
right-direction group. Since the pure response has zero station
evaluation, it is the one-dimensional kernel of the half bank. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def semiHalfEval (a:Fin 3→K):Matrix (Fin 2×Fin 2) (Fin 2) K→ₗ[K]Matrix (Fin 2) (Fin 2) K where
  toFun M:=fun p q=>∑ j:Fin 2,a (semiAxes j)*M (p,j) q
  map_add' X Y:=by
    ext p q
    change (∑j:Fin 2,a (semiAxes j)*(X (p,j) q+Y (p,j) q))=
      (∑j:Fin 2,a (semiAxes j)*X (p,j) q)+(∑j:Fin 2,a (semiAxes j)*Y (p,j) q)
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' t X:=by
    ext p q
    change (∑j:Fin 2,a (semiAxes j)*(t*X (p,j) q))=t*∑j:Fin 2,a (semiAxes j)*X (p,j) q
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring

theorem semiHalfEval_commute (a:Fin 3→K) (ha:a 2=0):
    (semiHalfEval a).comp semiHalfProject=projectedPairEval a:=by
  apply LinearMap.ext
  intro M
  ext p q
  change (∑ j:Fin 2,a (semiAxes j)*M (p,semiAxes j) q)=∑ j:Fin 3,a j*M (p,j) q
  simp [semiAxes,Fin.sum_univ_two,Fin.sum_univ_three,ha]

theorem SemiHalfGroupFrame.projected_half_range
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit} {G:Finset I}
    (FR:SemiHalfGroupFrame c G) (hB:Function.Injective (partialBetaLin T G))
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec 2) wf).val=Matrix.vecMulVec (unitVec 2) c.f)
    (hg:(PartialRep T eta G hB (unitVec 2) wg).val=Matrix.vecMulVec (unitVec 2) c.g)
    (hm:∀ i∈G,T.maskLin eta (unitVec 2) i≠0):
    ((partialSecondSpanMap T eta G).range.map (responseDropPair semiAxes wf wg)).map semiHalfProject=
      (selectorDyadMap (fun j=>semiHalfLeft (T.W (FR.e j))) (fun j=>c.project ((T.V (FR.e j)).mulVec (unitVec 2)))).range:=by
  let D:=(literalDMap T G semiAxes (unitVec 2)).range
  let P:=literalRightProbeMap c.f c.g
  let H:=semiHalfProject (K:=K) (R:=Fin 3)
  let Hr:=semiHalfProject (K:=K) (R:=Fin 2)
  let Pr:=semiHalfRightMap c.f c.g
  let F:=selectorDyadMap (fun j=>semiHalfLeft (T.W (FR.e j))) (fun j=>(T.V (FR.e j)).mulVec (unitVec 2))
  have hD:D.map P=(partialSecondSpanMap T eta G).range.map (responseDropPair semiAxes wf wg):=
    c.literal_right_projection_bank G hB semiAxes (unitVec 2) wf wg hf hg hm
  have hEq:D.map H=F.range:=(semi_literal_half_bank T G).trans FR.hEq.symm
  have hF:Pr.comp F=selectorDyadMap (fun j=>semiHalfLeft (T.W (FR.e j))) (fun j=>c.project ((T.V (FR.e j)).mulVec (unitVec 2))):=by
    apply LinearMap.ext
    intro x
    ext p q
    change Pr (∑ j,x j•Matrix.vecMulVec (semiHalfLeft (T.W (FR.e j))) ((T.V (FR.e j)).mulVec (unitVec 2))) p q=_
    simp only [map_sum,map_smul]
    dsimp [Pr]
    simp only [c.semiHalfRightMap_dyad]
    rfl
  change _=((selectorDyadMap (fun j=>semiHalfLeft (T.W (FR.e j))) (fun j=>c.project ((T.V (FR.e j)).mulVec (unitVec 2)))).range)
  rw [←hD,←Submodule.map_comp,semiHalf_project_right_commute,Submodule.map_comp,hEq,←LinearMap.range_comp,hF]

theorem RegularResponseRows.semi_fzero_pure_half_direction
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec 2) wf).val=Matrix.vecMulVec (unitVec 2) c.f)
    (hg:(PartialRep T eta G hB (unitVec 2) wg).val=Matrix.vecMulVec (unitVec 2) c.g)
    (hOrig:wg=restrictedSecondWord T eta G z)
    (hm:∀ i∈G,T.maskLin eta (unitVec 2) i≠0)
    (FR:SemiHalfGroupFrame c G) (a p theta:Fin 3→K)
    (hp:p∉K∙unitVec 2) (hpa:dotProduct p a=0) (ha:a 2=0)
    (hF:dotProduct c.f theta=0)
    (hA:∀ i∉G,T.alpha (Matrix.vecMulVec theta p) i=0)
    (hR:1≤Module.finrank K ((pairDropRows semiAxes).comp (partialProbePairAt T eta G hB wf wg theta)).range):
    ∃ j:Fin 3, dotProduct c.g ((T.V (FR.e j)).mulVec (unitVec 2))=0∧
      dotProduct c.f ((T.V (FR.e j)).mulVec (unitVec 2))≠0 ∧
      ∃ x:Fin 3→K,x j≠0 ∧
        (∀ l,x l≠0→dotProduct c.g ((T.V (FR.e l)).mulVec (unitVec 2))=0∧
          dotProduct c.f ((T.V (FR.e l)).mulVec (unitVec 2))≠0) ∧
        semiHalfEval a (selectorDyadMap (fun j=>semiHalfLeft (T.W (FR.e j))) (fun j=>c.project ((T.V (FR.e j)).mulVec (unitVec 2))) x)=0:=by
  let Q:=(pairDropRows semiAxes).comp (partialProbePairAt T eta G hB wf wg theta)
  have hn:Q.range≠⊥:=by intro he;rw [he,finrank_bot] at hR;omega
  obtain ⟨B,hB',hBn⟩:=(Submodule.ne_bot_iff _).mp hn
  obtain ⟨u,hu⟩:=hB'
  have hu':pairDropRows semiAxes (partialProbePairAt T eta G hB wf wg theta u)=B:=hu
  have hPure(Bp:Fin 2):B Bp 1=0:=by
    rw [←hu',partialProbePairAt_projected_apply]
    change ((PartialRep T eta G hB u wg).val.mulVec theta) (semiAxes Bp)=0
    rw [hOrig]
    change ((PartialRep T eta G hB u ⟨supportRestrict G z.val,partialSecondConductor_restrict T eta G z⟩).val.mulVec theta) (semiAxes Bp)=0
    rw [partialRep_restrict_original_word h,c.hform,Matrix.add_mulVec,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec]
    fin_cases Bp <;>simp [hF,op_smul_eq_smul,rankOneDiagonalUnit_mulVec,semiAxes,unitVec,Pi.single_apply]
  have hM:projectedOuterPair p B∈(partialSecondSpanMap T eta G).range.map (responseDropPair semiAxes wf wg):=by
    rw [←hu',partialProbePairAt_projected_apply]
    exact projected_response_outer_mem h eta G hB semiAxes wf wg p theta u hA
  let F:=selectorDyadMap (fun j=>semiHalfLeft (T.W (FR.e j))) (fun j=>c.project ((T.V (FR.e j)).mulVec (unitVec 2)))
  have hM':semiHalfProject (projectedOuterPair p B)∈F.range:=FR.projected_half_range hB wf wg hf hg hm ▸ ⟨_,hM,rfl⟩
  have hM0:semiHalfProject (projectedOuterPair p B)≠0:=by
    have hp0:∃ j:Fin 2,p (semiAxes j)≠0:=by
      by_contra! hh
      apply hp
      refine Submodule.mem_span_singleton.mpr ⟨p 2,?_⟩
      funext j
      have h0:p 0=0:=hh 0
      have h1:p 1=0:=hh 1
      fin_cases j <;>simp [unitVec,Pi.smul_apply,Pi.single_apply,h0,h1]
    obtain ⟨j,hj⟩:=hp0
    intro he
    apply hBn
    ext r s
    have hh:=congrFun (congrFun he (r,j)) s
    change p (semiAxes j)*B r s=0 at hh
    exact (mul_eq_zero.mp hh).resolve_left hj
  obtain ⟨x,hx⟩:=hM'
  have hx0:x≠0:=fun he=>hM0 (by rw [←hx,he,map_zero])
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hx0
  have hPureAt(j:Fin 3)(hj:x j≠0):dotProduct c.g ((T.V (FR.e j)).mulVec (unitVec 2))=0∧
      dotProduct c.f ((T.V (FR.e j)).mulVec (unitVec 2))≠0:=by
    have he:=congrArg (Matrix.vecMul (FR.p j)) hx
    change Matrix.vecMul (FR.p j) (∑ l,x l•Matrix.vecMulVec (semiHalfLeft (T.W (FR.e l))) (c.project ((T.V (FR.e l)).mulVec (unitVec 2))))=_ at he
    simp only [Matrix.vecMul_sum,Matrix.vecMul_smul,Matrix.vecMul_vecMulVec,FR.hp,ite_smul,one_smul,zero_smul,smul_ite,smul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true] at he
    have hProj0:c.project ((T.V (FR.e j)).mulVec (unitVec 2))≠0:=by
      intro hz
      have hg0:Matrix.vecMulVec (semiHalfLeft (T.W (FR.e j))) ((T.V (FR.e j)).mulVec (unitVec 2))∈
        dyadTwoBank (fun i:G=>semiHalfLeft (T.W i.val)) (fun i:G=>(T.V i.val).mulVec (unitVec 2)):=Submodule.subset_span ⟨⟨FR.e j,FR.hG j⟩,rfl⟩
      have hZ:(⟨_,hg0⟩:dyadTwoBank (fun i:G=>semiHalfLeft (T.W i.val)) (fun i:G=>(T.V i.val).mulVec (unitVec 2)))=0:=
        FR.hInj (by
          change semiHalfRightMap c.f c.g (Matrix.vecMulVec (semiHalfLeft (T.W (FR.e j))) ((T.V (FR.e j)).mulVec (unitVec 2)))=semiHalfRightMap c.f c.g 0
          rw [c.semiHalfRightMap_dyad,hz,Matrix.vecMulVec_zero,map_zero])
      have hh:=congrArg Subtype.val hZ
      have hp0:=FR.hp j j
      have he:=congrArg (Matrix.vecMul (FR.p j)) hh
      exact FR.hV j (by simpa [hp0,Matrix.vecMul_vecMulVec] using he)
    have hG0:dotProduct c.g ((T.V (FR.e j)).mulVec (unitVec 2))=0:=by
      have he':x j•c.project ((T.V (FR.e j)).mulVec (unitVec 2))=Matrix.vecMul (FR.p j) (semiHalfProject (projectedOuterPair p B)):=by simpa using he
      have hh:=congrFun he' 1
      have hz:Matrix.vecMul (FR.p j) (semiHalfProject (projectedOuterPair p B)) 1=0:=by
        change (∑ i:Fin 2×Fin 2,FR.p j i*(p (semiAxes i.2)*B i.1 1))=0
        simp [hPure]
      rw [hz] at hh
      change x j*dotProduct c.g ((T.V (FR.e j)).mulVec (unitVec 2))=0 at hh
      exact (mul_eq_zero.mp hh).resolve_left hj
    have hF0:dotProduct c.f ((T.V (FR.e j)).mulVec (unitVec 2))≠0:=by
      intro he
      apply hProj0
      funext l;fin_cases l <;>assumption
    exact ⟨hG0,hF0⟩
  refine ⟨j,(hPureAt j hj).1,(hPureAt j hj).2,x,hj,hPureAt,?_⟩
  change semiHalfEval a (F x)=0
  rw [hx,←LinearMap.comp_apply,semiHalfEval_commute a ha,projectedPairEval_outer,hpa,zero_smul]

#print axioms semiHalfEval_commute
#print axioms SemiHalfGroupFrame.projected_half_range
#print axioms RegularResponseRows.semi_fzero_pure_half_direction
end M3Atoms
