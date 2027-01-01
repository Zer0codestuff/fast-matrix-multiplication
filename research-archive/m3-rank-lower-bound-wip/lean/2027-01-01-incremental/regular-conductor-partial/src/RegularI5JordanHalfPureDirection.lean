import RegularI5JordanRightGroupFrame
import RegularI5JordanHalfKernel
/-! The f(theta)=0 quotient response is supported in the first
word column. A binary left selector extracts its fixed literal
right-direction group. Since the pure response has zero station
evaluation, it is the one-dimensional kernel of the half bank. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def jordanHalfEval (a:Fin 3→K):Matrix (Fin 2×Fin 2) (Fin 2) K→ₗ[K]Matrix (Fin 2) (Fin 2) K where
  toFun M:=fun p q=>∑ j:Fin 2,a (jordanAxes j)*M (p,j) q
  map_add' X Y:=by
    ext p q
    change (∑j:Fin 2,a (jordanAxes j)*(X (p,j) q+Y (p,j) q))=
      (∑j:Fin 2,a (jordanAxes j)*X (p,j) q)+(∑j:Fin 2,a (jordanAxes j)*Y (p,j) q)
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' t X:=by
    ext p q
    change (∑j:Fin 2,a (jordanAxes j)*(t*X (p,j) q))=t*∑j:Fin 2,a (jordanAxes j)*X (p,j) q
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring

theorem jordanHalfEval_commute (a:Fin 3→K) (ha:a 0=0):
    (jordanHalfEval a).comp jordanHalfProject=projectedPairEval a:=by
  apply LinearMap.ext
  intro M
  ext p q
  change (∑ j:Fin 2,a (jordanAxes j)*M (p,jordanAxes j) q)=∑ j:Fin 3,a j*M (p,j) q
  simp [jordanAxes,Fin.sum_univ_two,Fin.sum_univ_three,ha]

theorem JordanHalfGroupFrame.projected_half_range
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {c:RegularResponseRows h eta z 1 rankOneJordanUnit} {G:Finset I}
    (FR:JordanHalfGroupFrame c G) (hB:Function.Injective (partialBetaLin T G))
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec 0) wf).val=Matrix.vecMulVec (unitVec 0) c.f)
    (hg:(PartialRep T eta G hB (unitVec 0) wg).val=Matrix.vecMulVec (unitVec 0) c.g)
    (hm:∀ i∈G,T.maskLin eta (unitVec 0) i≠0):
    ((partialSecondSpanMap T eta G).range.map (responseDropPair jordanAxes wf wg)).map jordanHalfProject=
      (selectorDyadMap (fun j=>jordanHalfLeft (T.W (FR.e j))) (fun j=>c.project ((T.V (FR.e j)).mulVec (unitVec 0)))).range:=by
  let D:=(literalDMap T G jordanAxes (unitVec 0)).range
  let P:=literalRightProbeMap c.f c.g
  let H:=jordanHalfProject (K:=K) (R:=Fin 3)
  let Hr:=jordanHalfProject (K:=K) (R:=Fin 2)
  let Pr:=jordanHalfRightMap c.f c.g
  let F:=selectorDyadMap (fun j=>jordanHalfLeft (T.W (FR.e j))) (fun j=>(T.V (FR.e j)).mulVec (unitVec 0))
  have hD:D.map P=(partialSecondSpanMap T eta G).range.map (responseDropPair jordanAxes wf wg):=
    c.literal_right_projection_bank G hB jordanAxes (unitVec 0) wf wg hf hg hm
  have hEq:D.map H=F.range:=(jordan_literal_half_bank T G).trans FR.hEq.symm
  have hF:Pr.comp F=selectorDyadMap (fun j=>jordanHalfLeft (T.W (FR.e j))) (fun j=>c.project ((T.V (FR.e j)).mulVec (unitVec 0))):=by
    apply LinearMap.ext
    intro x
    ext p q
    change Pr (∑ j,x j•Matrix.vecMulVec (jordanHalfLeft (T.W (FR.e j))) ((T.V (FR.e j)).mulVec (unitVec 0))) p q=_
    simp only [map_sum,map_smul]
    dsimp [Pr]
    simp only [c.jordanHalfRightMap_dyad]
    rfl
  change _=((selectorDyadMap (fun j=>jordanHalfLeft (T.W (FR.e j))) (fun j=>c.project ((T.V (FR.e j)).mulVec (unitVec 0)))).range)
  rw [←hD,←Submodule.map_comp,jordanHalf_project_right_commute,Submodule.map_comp,hEq,←LinearMap.range_comp,hF]

theorem RegularResponseRows.jordan_fzero_pure_half_direction
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec 0) wf).val=Matrix.vecMulVec (unitVec 0) c.f)
    (hg:(PartialRep T eta G hB (unitVec 0) wg).val=Matrix.vecMulVec (unitVec 0) c.g)
    (hOrig:wf=restrictedSecondWord T eta G z)
    (hm:∀ i∈G,T.maskLin eta (unitVec 0) i≠0)
    (FR:JordanHalfGroupFrame c G) (a p theta:Fin 3→K)
    (hp:p∉K∙unitVec 0) (hpa:dotProduct p a=0) (ha:a 0=0)
    (hF:dotProduct c.f theta=0)
    (hA:∀ i∉G,T.alpha (Matrix.vecMulVec theta p) i=0)
    (hR:1≤Module.finrank K ((pairDropRows jordanAxes).comp (partialProbePairAt T eta G hB wf wg theta)).range):
    ∃ j:Fin 3, dotProduct c.f ((T.V (FR.e j)).mulVec (unitVec 0))=0∧
      dotProduct c.g ((T.V (FR.e j)).mulVec (unitVec 0))≠0 ∧
      ∃ x:Fin 3→K,x j≠0 ∧
        (∀ l,x l≠0→dotProduct c.f ((T.V (FR.e l)).mulVec (unitVec 0))=0∧
          dotProduct c.g ((T.V (FR.e l)).mulVec (unitVec 0))≠0) ∧
        jordanHalfEval a (selectorDyadMap (fun j=>jordanHalfLeft (T.W (FR.e j))) (fun j=>c.project ((T.V (FR.e j)).mulVec (unitVec 0))) x)=0:=by
  let Q:=(pairDropRows jordanAxes).comp (partialProbePairAt T eta G hB wf wg theta)
  have hn:Q.range≠⊥:=by intro he;rw [he,finrank_bot] at hR;omega
  obtain ⟨B,hB',hBn⟩:=(Submodule.ne_bot_iff _).mp hn
  obtain ⟨u,hu⟩:=hB'
  have hu':pairDropRows jordanAxes (partialProbePairAt T eta G hB wf wg theta u)=B:=hu
  have hPure(Bp:Fin 2):B Bp 0=0:=by
    rw [←hu',partialProbePairAt_projected_apply]
    change ((PartialRep T eta G hB u wf).val.mulVec theta) (jordanAxes Bp)=0
    rw [hOrig]
    rw [c.jordan_true_probe_eval G hB theta u,hF,zero_smul,zero_add]
    fin_cases Bp <;>simp [jordanAxes,unitVec,Pi.smul_apply,Pi.single_apply]
  have hM:projectedOuterPair p B∈(partialSecondSpanMap T eta G).range.map (responseDropPair jordanAxes wf wg):=by
    rw [←hu',partialProbePairAt_projected_apply]
    exact projected_response_outer_mem h eta G hB jordanAxes wf wg p theta u hA
  let F:=selectorDyadMap (fun j=>jordanHalfLeft (T.W (FR.e j))) (fun j=>c.project ((T.V (FR.e j)).mulVec (unitVec 0)))
  have hM':jordanHalfProject (projectedOuterPair p B)∈F.range:=FR.projected_half_range hB wf wg hf hg hm ▸ ⟨_,hM,rfl⟩
  have hM0:jordanHalfProject (projectedOuterPair p B)≠0:=by
    have hp0:∃ j:Fin 2,p (jordanAxes j)≠0:=by
      by_contra! hh
      apply hp
      refine Submodule.mem_span_singleton.mpr ⟨p 0,?_⟩
      funext j
      have h0:p 1=0:=hh 0
      have h1:p 2=0:=hh 1
      fin_cases j <;>simp [unitVec,Pi.smul_apply,Pi.single_apply,h0,h1]
    obtain ⟨j,hj⟩:=hp0
    intro he
    apply hBn
    ext r s
    have hh:=congrFun (congrFun he (r,j)) s
    change p (jordanAxes j)*B r s=0 at hh
    exact (mul_eq_zero.mp hh).resolve_left hj
  obtain ⟨x,hx⟩:=hM'
  have hx0:x≠0:=fun he=>hM0 (by rw [←hx,he,map_zero])
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hx0
  have hPureAt(j:Fin 3)(hj:x j≠0):dotProduct c.f ((T.V (FR.e j)).mulVec (unitVec 0))=0∧
      dotProduct c.g ((T.V (FR.e j)).mulVec (unitVec 0))≠0:=by
    have he:=congrArg (Matrix.vecMul (FR.p j)) hx
    change Matrix.vecMul (FR.p j) (∑ l,x l•Matrix.vecMulVec (jordanHalfLeft (T.W (FR.e l))) (c.project ((T.V (FR.e l)).mulVec (unitVec 0))))=_ at he
    simp only [Matrix.vecMul_sum,Matrix.vecMul_smul,Matrix.vecMul_vecMulVec,FR.hp,ite_smul,one_smul,zero_smul,smul_ite,smul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true] at he
    have hProj0:c.project ((T.V (FR.e j)).mulVec (unitVec 0))≠0:=by
      intro hz
      have hg0:Matrix.vecMulVec (jordanHalfLeft (T.W (FR.e j))) ((T.V (FR.e j)).mulVec (unitVec 0))∈
        dyadTwoBank (fun i:G=>jordanHalfLeft (T.W i.val)) (fun i:G=>(T.V i.val).mulVec (unitVec 0)):=Submodule.subset_span ⟨⟨FR.e j,FR.hG j⟩,rfl⟩
      have hZ:(⟨_,hg0⟩:dyadTwoBank (fun i:G=>jordanHalfLeft (T.W i.val)) (fun i:G=>(T.V i.val).mulVec (unitVec 0)))=0:=
        FR.hInj (by
          change jordanHalfRightMap c.f c.g (Matrix.vecMulVec (jordanHalfLeft (T.W (FR.e j))) ((T.V (FR.e j)).mulVec (unitVec 0)))=jordanHalfRightMap c.f c.g 0
          rw [c.jordanHalfRightMap_dyad,hz,Matrix.vecMulVec_zero,map_zero])
      have hh:=congrArg Subtype.val hZ
      have hp0:=FR.hp j j
      have he:=congrArg (Matrix.vecMul (FR.p j)) hh
      exact FR.hV j (by simpa [hp0,Matrix.vecMul_vecMulVec] using he)
    have hG0:dotProduct c.f ((T.V (FR.e j)).mulVec (unitVec 0))=0:=by
      have he':x j•c.project ((T.V (FR.e j)).mulVec (unitVec 0))=Matrix.vecMul (FR.p j) (jordanHalfProject (projectedOuterPair p B)):=by simpa using he
      have hh:=congrFun he' 0
      have hz:Matrix.vecMul (FR.p j) (jordanHalfProject (projectedOuterPair p B)) 0=0:=by
        change (∑ i:Fin 2×Fin 2,FR.p j i*(p (jordanAxes i.2)*B i.1 0))=0
        simp [hPure]
      rw [hz] at hh
      change x j*dotProduct c.f ((T.V (FR.e j)).mulVec (unitVec 0))=0 at hh
      exact (mul_eq_zero.mp hh).resolve_left hj
    have hF0:dotProduct c.g ((T.V (FR.e j)).mulVec (unitVec 0))≠0:=by
      intro he
      apply hProj0
      funext l;fin_cases l <;>assumption
    exact ⟨hG0,hF0⟩
  refine ⟨j,(hPureAt j hj).1,(hPureAt j hj).2,x,hj,hPureAt,?_⟩
  change jordanHalfEval a (F x)=0
  rw [hx,←LinearMap.comp_apply,jordanHalfEval_commute a ha,projectedPairEval_outer,hpa,zero_smul]

#print axioms jordanHalfEval_commute
#print axioms JordanHalfGroupFrame.projected_half_range
#print axioms RegularResponseRows.jordan_fzero_pure_half_direction
end M3Atoms
