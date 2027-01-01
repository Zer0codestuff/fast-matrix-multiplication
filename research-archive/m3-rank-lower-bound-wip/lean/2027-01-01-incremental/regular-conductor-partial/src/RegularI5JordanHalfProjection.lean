import RegularI5ProjectedResponseExact
import RegularI5JordanBinaryBank
/-! Project the six-dimensional f(theta)=0 outer bank onto the
physical binary half. The three independent special-row response
copies lie in the kernel, so its projected rank is at most three. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def jordanHalfProject {R:Type*}:Matrix (Fin 2×Fin 3) R K→ₗ[K]Matrix (Fin 2×Fin 2) R K where
  toFun M:=fun p q=>M (p.1,jordanAxes p.2) q
  map_add' X Y:=rfl
  map_smul' t X:=rfl

def jordanHalfLeft (M:Matrix (Fin 3) (Fin 3) K):Fin 2×Fin 2→K:=fun p=>M (jordanAxes p.1) (jordanAxes p.2)

def jordanHalfFunction : Matrix (Fin 2) (Fin 2) K→ₗ[K](Fin 2×Fin 2→K) where
  toFun M:=fun p=>M p.1 p.2
  map_add' X Y:=rfl
  map_smul' t X:=rfl

theorem jordanHalfFunction_injective : Function.Injective (jordanHalfFunction (K:=K)):=by
  intro A B he
  ext p q
  exact congrFun he (p,q)

theorem jordanHalfLeft_eq (M:Matrix (Fin 3) (Fin 3) K):jordanHalfLeft M=jordanHalfFunction (jordanBinaryCut M):=rfl

theorem jordanHalfProject_dyad {R:Type*} (X:Fin 2×Fin 3→K) (v:R→K):
    jordanHalfProject (Matrix.vecMulVec X v)=Matrix.vecMulVec (fun p=>X (p.1,jordanAxes p.2)) v:=rfl

theorem jordanHalfProject_outer_zero (B:Matrix (Fin 2) (Fin 2) K):jordanHalfProject (projectedOuterPair (unitVec 0) B)=0:=by
  ext p q
  have hAx:∀ j:Fin 2,jordanAxes j≠0:=by intro j;fin_cases j <;>decide
  have hn:=hAx p.2
  change unitVec (K:=K) 0 (jordanAxes p.2)*B p.1 q=0
  simp [unitVec,Pi.single_apply,hn]

theorem RegularResponseRows.jordan_half_project_rank_le_three
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec 0) wf).val=Matrix.vecMulVec (unitVec 0) c.f)
    (hg:(PartialRep T eta G hB (unitVec 0) wg).val=Matrix.vecMulVec (unitVec 0) c.g)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hU:∀ i∉G,Matrix.vecMul (unitVec 0) (T.U i)=0)
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=5)
    (hL:Module.finrank K ((partialSecondSpanMap T eta G).range.map (responseDropPair jordanAxes wf wg))≤6):
    Module.finrank K (((partialSecondSpanMap T eta G).range.map (responseDropPair jordanAxes wf wg)).map jordanHalfProject)≤3:=by
  let k:=unitVec (K:=K) 0
  let L:=(partialSecondSpanMap T eta G).range.map (responseDropPair jordanAxes wf wg)
  let R1:=(partialSecondResponseSpace T eta G hB).map (projectedResponsePair jordanAxes wf wg)
  have hAxes:∀ j:Fin 2,jordanAxes j≠0:=by intro j;fin_cases j <;>decide
  have hCov:∀ j:Fin 3,j=0∨∃ i:Fin 2,jordanAxes i=j:=by intro j;fin_cases j;exact Or.inl rfl;exact Or.inr ⟨0,rfl⟩;exact Or.inr ⟨1,rfl⟩
  have hR1:Module.finrank K R1=3:=c.projected_response_rank_exact_three G hB jordanAxes 0 hCov hAxes wf wg hf hg hframe hl
  have hK:∀ r∈R1,projectedOuterPair k r∈L:=by
    intro r hr
    have hle:R1≤L.comap (projectedOuterPair k):=by
      change ((partialSecondResponseSpace T eta G hB).map (projectedResponsePair jordanAxes wf wg))≤_
      unfold partialSecondResponseSpace
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨⟨u,t⟩,rfl⟩,rfl⟩
      exact projected_response_outer_mem h eta G hB jordanAxes wf wg k t u (fun i hi=>by rw [alpha_outer_eval,hU i hi,zero_dotProduct])
    exact hle hr
  let F:=(projectedOuterPair k).domRestrict R1
  have hFi:Function.Injective F:=by
    intro x y he
    apply Subtype.ext
    have hh:=congrArg (projectedPairEval k) he
    simpa [F,projectedPairEval_outer,k,unitVec,dotProduct_single_one] using hh
  have hFr:F.range≤L⊓(jordanHalfProject (K:=K) (R:=Fin 2)).ker:=by
    rintro _ ⟨x,rfl⟩
    exact ⟨hK _ x.property,LinearMap.mem_ker.mpr (jordanHalfProject_outer_zero x.val)⟩
  have hd:=Submodule.finrank_mono hFr
  rw [LinearMap.finrank_range_of_inj hFi,hR1] at hd
  have hd2:=finrank_map_inf_ker L (jordanHalfProject (K:=K) (R:=Fin 2))
  change Module.finrank K L≤6 at hL
  change Module.finrank K (L.map (jordanHalfProject (K:=K) (R:=Fin 2)))≤3
  omega

theorem RegularResponseRows.jordan_half_literal_projection_rank
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec 0) wf).val=Matrix.vecMulVec (unitVec 0) c.f)
    (hg:(PartialRep T eta G hB (unitVec 0) wg).val=Matrix.vecMulVec (unitVec 0) c.g)
    (hm:∀ i∈G,T.maskLin eta (unitVec 0) i≠0)
    (hL:Module.finrank K (((partialSecondSpanMap T eta G).range.map (responseDropPair jordanAxes wf wg)).map jordanHalfProject)≤3):
    Module.finrank K (dyadTwoBank (fun i:G=>jordanHalfLeft (T.W i.val))
      (fun i:G=>c.project ((T.V i.val).mulVec (unitVec 0))))≤3:=by
  let D:=literalDMap T G jordanAxes (unitVec 0)
  let P:=literalRightProbeMap c.f c.g
  let L:=(partialSecondSpanMap T eta G).range.map (responseDropPair jordanAxes wf wg)
  have hEq:D.range.map P=L:=c.literal_right_projection_bank G hB jordanAxes (unitVec 0) wf wg hf hg hm
  have hle:dyadTwoBank (fun i:G=>jordanHalfLeft (T.W i.val)) (fun i:G=>c.project ((T.V i.val).mulVec (unitVec 0)))≤L.map jordanHalfProject:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he:D (Pi.single i 1)=Matrix.vecMulVec (dropResponseRows jordanAxes (T.W i.val)) ((T.V i.val).mulVec (unitVec 0)):=by
      simp [D,literalDMap,bankMap,Pi.single_apply,ite_smul]
    have hP:P (D (Pi.single i 1))∈L:=hEq ▸ ⟨_,⟨Pi.single i 1,rfl⟩,rfl⟩
    refine ⟨_,hP,?_⟩
    rw [he,c.literal_projection_outer_value,jordanHalfProject_dyad]
    rfl
  exact (Submodule.finrank_mono hle).trans hL

#print axioms RegularResponseRows.jordan_half_project_rank_le_three
#print axioms RegularResponseRows.jordan_half_literal_projection_rank
end M3Atoms
