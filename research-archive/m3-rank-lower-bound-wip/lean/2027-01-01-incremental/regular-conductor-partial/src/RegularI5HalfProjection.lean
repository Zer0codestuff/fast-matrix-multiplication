import RegularI5ProjectedResponseExact
import RegularI5BinaryBank
/-! Project the six-dimensional f(theta)=0 outer bank onto the
physical binary half. The three independent special-row response
copies lie in the kernel, so its projected rank is at most three. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def semiHalfProject {R:Type*}:Matrix (Fin 2×Fin 3) R K→ₗ[K]Matrix (Fin 2×Fin 2) R K where
  toFun M:=fun p q=>M (p.1,semiAxes p.2) q
  map_add' X Y:=rfl
  map_smul' t X:=rfl

def semiHalfLeft (M:Matrix (Fin 3) (Fin 3) K):Fin 2×Fin 2→K:=fun p=>M (semiAxes p.1) (semiAxes p.2)

def semiHalfFunction : Matrix (Fin 2) (Fin 2) K→ₗ[K](Fin 2×Fin 2→K) where
  toFun M:=fun p=>M p.1 p.2
  map_add' X Y:=rfl
  map_smul' t X:=rfl

theorem semiHalfFunction_injective : Function.Injective (semiHalfFunction (K:=K)):=by
  intro A B he
  ext p q
  exact congrFun he (p,q)

theorem semiHalfLeft_eq (M:Matrix (Fin 3) (Fin 3) K):semiHalfLeft M=semiHalfFunction (semiBinaryCut M):=rfl

theorem semiHalfProject_dyad {R:Type*} (X:Fin 2×Fin 3→K) (v:R→K):
    semiHalfProject (Matrix.vecMulVec X v)=Matrix.vecMulVec (fun p=>X (p.1,semiAxes p.2)) v:=rfl

theorem semiHalfProject_outer_zero (B:Matrix (Fin 2) (Fin 2) K):semiHalfProject (projectedOuterPair (unitVec 2) B)=0:=by
  ext p q
  have hAx:∀ j:Fin 2,semiAxes j≠2:=by intro j;fin_cases j <;>decide
  have hn:=hAx p.2
  change unitVec (K:=K) 2 (semiAxes p.2)*B p.1 q=0
  simp [unitVec,Pi.single_apply,hn]

theorem RegularResponseRows.semi_half_project_rank_le_three
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec 2) wf).val=Matrix.vecMulVec (unitVec 2) c.f)
    (hg:(PartialRep T eta G hB (unitVec 2) wg).val=Matrix.vecMulVec (unitVec 2) c.g)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hU:∀ i∉G,Matrix.vecMul (unitVec 2) (T.U i)=0)
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=5)
    (hL:Module.finrank K ((partialSecondSpanMap T eta G).range.map (responseDropPair semiAxes wf wg))≤6):
    Module.finrank K (((partialSecondSpanMap T eta G).range.map (responseDropPair semiAxes wf wg)).map semiHalfProject)≤3:=by
  let k:=unitVec (K:=K) 2
  let L:=(partialSecondSpanMap T eta G).range.map (responseDropPair semiAxes wf wg)
  let R1:=(partialSecondResponseSpace T eta G hB).map (projectedResponsePair semiAxes wf wg)
  have hAxes:∀ j:Fin 2,semiAxes j≠2:=by intro j;fin_cases j <;>decide
  have hCov:∀ j:Fin 3,j=2∨∃ i:Fin 2,semiAxes i=j:=by intro j;fin_cases j;exact Or.inr ⟨0,rfl⟩;exact Or.inr ⟨1,rfl⟩;exact Or.inl rfl
  have hR1:Module.finrank K R1=3:=c.projected_response_rank_exact_three G hB semiAxes 2 hCov hAxes wf wg hf hg hframe hl
  have hK:∀ r∈R1,projectedOuterPair k r∈L:=by
    intro r hr
    have hle:R1≤L.comap (projectedOuterPair k):=by
      change ((partialSecondResponseSpace T eta G hB).map (projectedResponsePair semiAxes wf wg))≤_
      unfold partialSecondResponseSpace
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨⟨u,t⟩,rfl⟩,rfl⟩
      exact projected_response_outer_mem h eta G hB semiAxes wf wg k t u (fun i hi=>by rw [alpha_outer_eval,hU i hi,zero_dotProduct])
    exact hle hr
  let F:=(projectedOuterPair k).domRestrict R1
  have hFi:Function.Injective F:=by
    intro x y he
    apply Subtype.ext
    have hh:=congrArg (projectedPairEval k) he
    simpa [F,projectedPairEval_outer,k,unitVec,dotProduct_single_one] using hh
  have hFr:F.range≤L⊓(semiHalfProject (K:=K) (R:=Fin 2)).ker:=by
    rintro _ ⟨x,rfl⟩
    exact ⟨hK _ x.property,LinearMap.mem_ker.mpr (semiHalfProject_outer_zero x.val)⟩
  have hd:=Submodule.finrank_mono hFr
  rw [LinearMap.finrank_range_of_inj hFi,hR1] at hd
  have hd2:=finrank_map_inf_ker L (semiHalfProject (K:=K) (R:=Fin 2))
  change Module.finrank K L≤6 at hL
  change Module.finrank K (L.map (semiHalfProject (K:=K) (R:=Fin 2)))≤3
  omega

theorem RegularResponseRows.semi_half_literal_projection_rank
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec 2) wf).val=Matrix.vecMulVec (unitVec 2) c.f)
    (hg:(PartialRep T eta G hB (unitVec 2) wg).val=Matrix.vecMulVec (unitVec 2) c.g)
    (hm:∀ i∈G,T.maskLin eta (unitVec 2) i≠0)
    (hL:Module.finrank K (((partialSecondSpanMap T eta G).range.map (responseDropPair semiAxes wf wg)).map semiHalfProject)≤3):
    Module.finrank K (dyadTwoBank (fun i:G=>semiHalfLeft (T.W i.val))
      (fun i:G=>c.project ((T.V i.val).mulVec (unitVec 2))))≤3:=by
  let D:=literalDMap T G semiAxes (unitVec 2)
  let P:=literalRightProbeMap c.f c.g
  let L:=(partialSecondSpanMap T eta G).range.map (responseDropPair semiAxes wf wg)
  have hEq:D.range.map P=L:=c.literal_right_projection_bank G hB semiAxes (unitVec 2) wf wg hf hg hm
  have hle:dyadTwoBank (fun i:G=>semiHalfLeft (T.W i.val)) (fun i:G=>c.project ((T.V i.val).mulVec (unitVec 2)))≤L.map semiHalfProject:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he:D (Pi.single i 1)=Matrix.vecMulVec (dropResponseRows semiAxes (T.W i.val)) ((T.V i.val).mulVec (unitVec 2)):=by
      simp [D,literalDMap,bankMap,Pi.single_apply,ite_smul]
    have hP:P (D (Pi.single i 1))∈L:=hEq ▸ ⟨_,⟨Pi.single i 1,rfl⟩,rfl⟩
    refine ⟨_,hP,?_⟩
    rw [he,c.literal_projection_outer_value,semiHalfProject_dyad]
    rfl
  exact (Submodule.finrank_mono hle).trans hL

#print axioms RegularResponseRows.semi_half_project_rank_le_three
#print axioms RegularResponseRows.semi_half_literal_projection_rank
end M3Atoms
