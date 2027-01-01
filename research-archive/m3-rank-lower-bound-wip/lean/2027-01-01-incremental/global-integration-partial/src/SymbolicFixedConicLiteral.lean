import FiveFixedConicQuadratic
import SymbolicNoQuadratic

/-! A fixed nonzero conic functional on a literal symbolic image
vanishes on the whole image. Five fixed low directions therefore
force every active literal U to have a single physical column ray. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3NoConic M3Atoms MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem symbolic_quad_literal_zero_all_sources
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (i:I) (c:Fin 6→K)
    (h:quad (fun k=>sourceEmbedding K (c k)) (((symbolicTape T).U i).mulVec (symbolicSource K))=0) :
    ∀ x:Fin 3→K,quad c ((T.U i).mulVec x)=0 := by
  let R:=MvPolynomial (Fin 3) K
  let F:=SourceField K
  let q:R:=∑ k:Fin 6,MvPolynomial.C (c k)*quadraticEvalPoly T i k
  have hz:algebraMap R F q=0:=by
    change algebraMap (MvPolynomial (Fin 3) K) (SourceField K)
      (∑ k:Fin 6,MvPolynomial.C (c k)*quadraticEvalPoly T i k)=0
    simp only [map_sum,map_mul,quadraticEvalPoly_symbolic]
    rw [quad_eval_word_sum] at h
    exact h
  have hq:q=0:=IsFractionRing.injective R F (by simpa using hz)
  intro x
  have hh:=congrArg (eval x) hq
  change eval x (∑ k:Fin 6,MvPolynomial.C (c k)*quadraticEvalPoly T i k)=eval x 0 at hh
  simp only [map_sum,map_mul,map_zero,eval_C,quadraticEvalPoly_eval] at hh
  rw [quad_eval_word_sum]
  exact hh

theorem sourceConstVec_line_reflect (x y:Fin 3→K) (hx:x≠0)
    (h:sourceConstVec y∈(SourceField K)∙sourceConstVec x) : y∈K∙x := by
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp h
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hx
  have hjF:sourceEmbedding K (x j)≠0:=fun he=>hj ((sourceEmbedding K).injective (he.trans (map_zero _).symm))
  have he:=congrFun ha j
  change a*sourceEmbedding K (x j)=sourceEmbedding K (y j) at he
  have ha':a=sourceEmbedding K (y j/x j):=by
    apply mul_right_cancel₀ hjF
    rw [he,map_div₀,div_mul_cancel₀ _ hjF]
  refine Submodule.mem_span_singleton.mpr ⟨y j/x j,?_⟩
  funext k
  apply (sourceEmbedding K).injective
  have hk:=congrFun ha k
  change sourceEmbedding K ((y j/x j)*x k)=sourceEmbedding K (y k)
  rw [map_mul,←ha']
  exact hk

theorem literal_eval_map_sourceConst
    (U:MatThree K) (x:Fin 3→K):
    (U.map (sourceEmbedding K)).mulVec (sourceConstVec x)=sourceConstVec (U.mulVec x):=by
  funext p
  simp [sourceConstVec,Matrix.mulVec,dotProduct,map_sum,map_mul]

theorem fixed_quadric_literal_is_low
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (i:I)
    (c:Fin 6→K) (A:(Fin 3→SourceField K)≃ₗ[SourceField K](Fin 3→SourceField K))
    (mu:SourceField K) (hmu:mu≠0)
    (hpull:∀ v,quad (fun k=>sourceEmbedding K (c k)) (A v)=mu*conicEquation v)
    (h:quad (fun k=>sourceEmbedding K (c k)) (((symbolicTape T).U i).mulVec (symbolicSource K))=0) :
    literalLowU T i := by
  let U:=T.U i
  have hall:=symbolic_quad_literal_zero_all_sources T i c h
  have hConic(x:Fin 3→K):conicEquation (A.symm (sourceConstVec (U.mulVec x)))=0:=by
    have hh:=quad_map (sourceEmbedding K) c (U.mulVec x)
    rw [←show T.U i=U from rfl,hall x,map_zero] at hh
    change quad (fun k=>sourceEmbedding K (c k)) (sourceConstVec (U.mulVec x))=0 at hh
    rw [←A.apply_symm_apply (sourceConstVec (U.mulVec x)),hpull] at hh
    exact (mul_eq_zero.mp hh).resolve_left hmu
  by_cases hU:U=0
  · refine ⟨Pi.single (0:Fin 3) (1:K),?_,?_⟩
    · intro hz;have hh:=congrFun hz 0;simp at hh
    · change U∈pointBank _
      rw [hU];exact Submodule.zero_mem _
  · have hex:∃ p:Fin 3,U.col p≠0:=by
      by_contra! hz
      exact hU (by ext p q;exact congrFun (hz q) p)
    obtain ⟨p,hp⟩:=hex
    let a:=U.col p
    refine ⟨a,hp,?_⟩
    intro q
    let b:=U.col q
    change b∈K∙a
    let x:=A.symm (sourceConstVec a)
    let y:=A.symm (sourceConstVec b)
    have hx:x≠0:=by
      intro hz
      apply hp
      apply source_constant_vec_injective
      have hh:=congrArg A hz
      simpa [x] using hh
    have hqx:conicEquation x=0:=by
      have hh:=hConic (Pi.single p 1)
      rw [Matrix.mulVec_single_one] at hh
      exact hh
    have hqy:conicEquation y=0:=by
      have hh:=hConic (Pi.single q 1)
      rw [Matrix.mulVec_single_one] at hh
      exact hh
    have hqs:conicEquation (x+y)=0:=by
      have hh:=hConic (Pi.single p 1+Pi.single q 1)
      rw [Matrix.mulVec_add,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at hh
      have he:sourceConstVec (a+b)=sourceConstVec a+sourceConstVec b:=by funext j;exact map_add _ _ _
      change conicEquation (A.symm (sourceConstVec (a+b)))=0 at hh
      rw [he,map_add] at hh
      exact hh
    obtain ⟨k,hk⟩:=Submodule.mem_span_singleton.mp (conic_two_sum_same_ray x y hx hqx hqy hqs)
    apply sourceConstVec_line_reflect a b hp
    refine Submodule.mem_span_singleton.mpr ⟨k,?_⟩
    have hh:=congrArg A hk
    simp only [map_smul,x,y,A.apply_symm_apply] at hh
    exact hh

set_option pp.fullNames true
#print axioms symbolic_quad_literal_zero_all_sources
#print axioms sourceConstVec_line_reflect
#print axioms literal_eval_map_sourceConst
#print axioms fixed_quadric_literal_is_low
end M3Integration
