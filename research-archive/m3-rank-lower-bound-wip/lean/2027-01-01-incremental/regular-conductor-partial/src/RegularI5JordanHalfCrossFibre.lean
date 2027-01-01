import RegularI5JordanRightGroupRank
import RegularI5JordanHalfPureDirection
/-! The projected cross-special bank is exactly the native
three-dimensional response. Its second-word column is onto binary
physical space, so its first-column-only kernel has dimension one.
This bounds the pure right fibre for EITHER projected normal rank,
without using a normal bank or an additional genericity condition. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def jordanProjectedCrossPart : Matrix (Fin 2×Fin 3) (Fin 2) K→ₗ[K]Matrix (Fin 2) (Fin 2) K where
  toFun M:=fun p q=>M (p,0) q
  map_add' X Y:=rfl
  map_smul' t X:=rfl

theorem jordanCrossPart_right_commute (f g:Fin 3→K):
    (jordanProjectedCrossPart (K:=K)).comp (literalRightProbeMap f g)=
      (binaryRightProject f g).comp jordanCrossPart:=by
  apply LinearMap.ext
  intro M
  ext p q
  rfl

theorem jordanProjectedCrossPart_special (M:Matrix (Fin 2) (Fin 2) K):
    jordanProjectedCrossPart (projectedOuterPair (unitVec 0) M)=M:=by
  ext p q
  change unitVec (K:=K) 0 0*M p q=M p q
  simp [unitVec]

def binaryFirstColumn:Matrix (Fin 2) (Fin 2) K→ₗ[K](Fin 2→K) where
  toFun M:=fun p=>M p 0
  map_add' X Y:=rfl
  map_smul' t X:=rfl

theorem RegularResponseRows.jordan_half_cross_exact
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec 0) wf).val=Matrix.vecMulVec (unitVec 0) c.f)
    (hg:(PartialRep T eta G hB (unitVec 0) wg).val=Matrix.vecMulVec (unitVec 0) c.g)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hm:∀ i∈G,T.maskLin eta (unitVec 0) i≠0)
    (hU:∀ i∉G,Matrix.vecMul (unitVec 0) (T.U i)=0)
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=5)
    (FR:JordanHalfGroupFrame c G)
    (hD:Module.finrank K (literalDMap T G jordanAxes (unitVec 0)).range≤7)
    (hL:Module.finrank K ((partialSecondSpanMap T eta G).range.map (responseDropPair jordanAxes wf wg))=6):
    let D:=(literalDMap T G jordanAxes (unitVec 0)).range
    let D0:=D⊓(jordanHalfProject (K:=K) (R:=Fin 3)).ker
    (D0.map jordanCrossPart).map (binaryRightProject c.f c.g)=
      (partialSecondResponseSpace T eta G hB).map (projectedResponsePair jordanAxes wf wg):=by
  let k:=unitVec (K:=K) 0
  let D:=(literalDMap T G jordanAxes k).range
  let P:=literalRightProbeMap c.f c.g
  let H:=jordanHalfProject (K:=K) (R:=Fin 3)
  let Hr:=jordanHalfProject (K:=K) (R:=Fin 2)
  let Pr:=jordanHalfRightMap c.f c.g
  let L:=(partialSecondSpanMap T eta G).range.map (responseDropPair jordanAxes wf wg)
  let D0:=D⊓H.ker
  let R1:=(partialSecondResponseSpace T eta G hB).map (projectedResponsePair jordanAxes wf wg)
  have he:D.map P=L:=c.literal_right_projection_bank G hB jordanAxes k wf wg hf hg hm
  have hProj:Module.finrank K (D.map P)=6:=he.symm ▸ hL
  have hD0:=c.jordan_half_kernel_dimensions G FR hD hProj
  have hi:Function.Injective (Pr.domRestrict (D.map H)):=(jordan_literal_half_bank T G).symm ▸ FR.hInj
  have hK:D0.map P=L⊓Hr.ker:=by
    change (D⊓H.ker).map P=_
    rw [mapped_kernel_of_injective_quotient_square D P H Hr Pr (jordanHalf_project_right_commute c.f c.g) hi,he]
  have hCross:(D0.map jordanCrossPart).map (binaryRightProject c.f c.g)=(D0.map P).map jordanProjectedCrossPart:=by
    rw [←Submodule.map_comp,←Submodule.map_comp,jordanCrossPart_right_commute]
  have hAxes:∀ j:Fin 2,jordanAxes j≠0:=by intro j;fin_cases j <;>decide
  have hCov:∀ j:Fin 3,j=0∨∃ i:Fin 2,jordanAxes i=j:=by intro j;fin_cases j;exact Or.inl rfl;exact Or.inr ⟨0,rfl⟩;exact Or.inr ⟨1,rfl⟩
  have hR:Module.finrank K R1=3:=c.projected_response_rank_exact_three G hB jordanAxes 0 hCov hAxes wf wg hf hg hframe hl
  have hIncl:R1≤(D0.map P).map jordanProjectedCrossPart:=by
    intro M hM
    have hh:R1≤L.comap (projectedOuterPair k):=by
      change ((partialSecondResponseSpace T eta G hB).map (projectedResponsePair jordanAxes wf wg))≤_
      unfold partialSecondResponseSpace
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨⟨u,t⟩,rfl⟩,rfl⟩
      exact projected_response_outer_mem h eta G hB jordanAxes wf wg k t u (fun i hi=>by rw [alpha_outer_eval,hU i hi,zero_dotProduct])
    refine ⟨projectedOuterPair k M,?_,jordanProjectedCrossPart_special M⟩
    rw [hK]
    exact ⟨hh hM,LinearMap.mem_ker.mpr (jordanHalfProject_outer_zero M)⟩
  have hRank:Module.finrank K ((D0.map P).map jordanProjectedCrossPart)≤3:=
    (Submodule.finrank_map_le _ _).trans_eq hD0.2
  change (D0.map jordanCrossPart).map (binaryRightProject c.f c.g)=R1
  rw [hCross]
  exact (Submodule.eq_of_le_of_finrank_le hIncl (by omega)).symm

theorem RegularResponseRows.jordan_response_first_column_full
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (wg:partialSecondConductor T eta G):
    ((partialSecondResponseSpace T eta G hB).map (projectedResponsePair jordanAxes (restrictedSecondWord T eta G z) wg)).map binaryFirstColumn=⊤:=by
  apply eq_top_iff.mpr
  intro y hy
  let u:Fin 3→K:=![0,y 0,y 1]
  let Q:=partialSecondResponse T eta G hB u c.theta0
  let wf:=restrictedSecondWord T eta G z
  refine ⟨projectedResponsePair jordanAxes wf wg Q,⟨Q,Submodule.subset_span ⟨(u,c.theta0),rfl⟩,rfl⟩,?_⟩
  funext j
  change ((PartialRep T eta G hB u wf).val.mulVec c.theta0) (jordanAxes j)=y j
  rw [c.jordan_true_probe_eval G hB c.theta0 u,c.hf0,c.hg0,one_smul,zero_smul,add_zero]
  fin_cases j <;>rfl

theorem pure_right_fibre_le_one_from_first_column
    (E:Submodule K (Matrix (Fin 2) (Fin 3) K)) (f g v:Fin 3→K)
    (hF:dotProduct f v=0) (hG:dotProduct g v≠0)
    (hR:Module.finrank K (E.map (binaryRightProject f g))=3)
    (hCol:(E.map (binaryRightProject f g)).map binaryFirstColumn=⊤):
    Module.finrank K (E.comap (outerRightLin v))≤1:=by
  let B:=E.map (binaryRightProject f g)
  let N:=B⊓(binaryFirstColumn (K:=K)).ker
  let X:=E.comap (outerRightLin v)
  let F:=((binaryRightProject f g).comp (outerRightLin v)).domRestrict X
  have hN:Module.finrank K N=1:=by
    have hh:=finrank_map_inf_ker B (binaryFirstColumn (K:=K))
    rw [hCol,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change 2+Module.finrank K N=Module.finrank K B at hh
    change Module.finrank K B=3 at hR
    omega
  have hVal(w:X):F w=Matrix.vecMulVec w.val ![0,dotProduct g v]:=by
    change Matrix.vecMulVec w.val v*literalRightProbeMatrix f g=_
    rw [Matrix.vecMulVec_mul]
    congr 1
    funext j
    fin_cases j
    · change dotProduct v f=0
      rw [dotProduct_comm]
      exact hF
    · simp [literalRightProbeMatrix,Matrix.vecMul,dotProduct,mul_comm]
  have hFN:F.range≤N:=by
    rintro _ ⟨w,rfl⟩
    refine ⟨⟨Matrix.vecMulVec w.val v,w.property,rfl⟩,?_⟩
    apply LinearMap.mem_ker.mpr
    rw [hVal]
    funext p
    change w.val p * (![0,dotProduct g v]:Fin 2→K) 0=0
    simp
  have hFi:Function.Injective F:=by
    intro x y he
    apply Subtype.ext
    rw [hVal,hVal] at he
    funext p
    have hh:=congrFun (congrFun he p) (1:Fin 2)
    exact mul_right_cancel₀ hG hh
  have hh:=Submodule.finrank_mono hFN
  rw [LinearMap.finrank_range_of_inj hFi,hN] at hh
  exact hh

#print axioms jordanCrossPart_right_commute
#print axioms RegularResponseRows.jordan_half_cross_exact
#print axioms RegularResponseRows.jordan_response_first_column_full
#print axioms pure_right_fibre_le_one_from_first_column
end M3Atoms
