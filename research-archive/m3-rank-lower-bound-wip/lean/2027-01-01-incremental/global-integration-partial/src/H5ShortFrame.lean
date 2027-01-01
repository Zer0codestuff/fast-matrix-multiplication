import H4ShortScalarExtension
import HankelFibreDimension
import HinvPhysicalEvaluation

/-! Rank-five short Hankel kernel has one generator with two
independent rows; the two shifts form the distinguished long-normal
pair and the affine root factor is their difference. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

theorem rank_five_short_dim (r:Fin 7→Fin 3→F) (hr:(movingHankel6 r).rank=5):
    Module.finrank F (ShortKernel r)=1 := by
  have hh:=(movingHankel6 r).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,hr,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin] at hh
  change Module.finrank F (ShortKernel r)=1
  change 5+Module.finrank F (ShortKernel r)=2*3 at hh
  omega

theorem rank_five_short_generator (r:Fin 7→Fin 3→F) (hr:(movingHankel6 r).rank=5)
    (hNo:∀a:Fin 2→F,∀v:Fin 3→F,a≠0→v≠0→shortRuling a v∉ShortKernel r):
    ∃ x:ShortKernel r, x≠0∧(∀y:ShortKernel r,∃c:F,y=c • x)∧
      LinearIndependent F (![shortRow r 0 x,shortRow r 1 x]:Fin 2→Fin 3→F) := by
  let b:=Module.finBasisOfFinrankEq F (ShortKernel r) (rank_five_short_dim r hr)
  let x:=b 0
  have hx:x≠0:=b.linearIndependent.ne_zero 0
  have hspan(y:ShortKernel r):∃c:F,y=c • x:=by
    refine ⟨b.equivFun y 0,?_⟩
    have hh:=b.sum_repr y
    simpa [x,Fin.sum_univ_one,Basis.equivFun_apply] using hh.symm
  refine ⟨x,hx,hspan,?_⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  by_contra hn
  push Not at hn
  have hnon:c 0≠0∨c 1≠0:=by
    by_contra h
    push Not at h
    obtain ⟨j,hj⟩:=hn
    apply hj
    fin_cases j
    · exact h.1
    · exact h.2
  have hf:Function.Injective (c 0 • shortRow r 0+c 1 • shortRow r 1):=
    pure_short_rows_injective r hNo _ _ hnon
  apply hx
  apply hf
  rw [map_zero]
  simpa [Fin.sum_univ_two,LinearMap.add_apply,LinearMap.smul_apply] using hc

theorem short_shift_pair_independent (r:Fin 7→Fin 3→F)
    (hr:∀ v:Fin 3→F,(∀ j:Fin 7,dotProduct (r j) v=0)→v=0)
    (x:ShortKernel r) (hx:x≠0):
    LinearIndependent F (![shortToLong 0 x.val,shortToLong 1 x.val]:Fin 2→Fin 3×Fin 3→F) := by
  let J:=ShortKernel r
  let A:=J.map (shortToLong (F:=F) 0)
  let B:=J.map (shortToLong (F:=F) 1)
  have hdis:A⊓B=⊥:=short_hankel_shift_disjoint r hr
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have he:c 0 • shortToLong 0 x.val= -(c 1 • shortToLong 1 x.val):=by
    have hh:c 0 • shortToLong 0 x.val+c 1 • shortToLong 1 x.val=0:=by
      simpa [Fin.sum_univ_two] using hc
    exact eq_neg_of_add_eq_zero_left hh
  have hm:c 0 • shortToLong 0 x.val∈A⊓B:=by
    refine ⟨A.smul_mem _ ⟨x.val,x.property,rfl⟩,?_⟩
    rw [he]
    exact B.neg_mem (B.smul_mem _ ⟨x.val,x.property,rfl⟩)
  rw [hdis,Submodule.mem_bot] at hm
  have hX:x.val≠0:=fun he=>hx (Subtype.ext he)
  have hzero(k:Fin 2):shortToLong k x.val≠0:=fun hz=>hX (shortToLong_injective k (hz.trans (map_zero _).symm))
  have h0:c 0=0:=(smul_eq_zero.mp hm).resolve_right (hzero 0)
  have h1:c 1=0:=by
    rw [h0,zero_smul,zero_eq_neg] at he
    exact (smul_eq_zero.mp he).resolve_right (hzero 1)
  intro j
  fin_cases j <;> assumption

theorem short_shift_eval_affine (u:Fin 2×Fin 3→F) (t:F):
    evalLong t (shortToLong 0 u)=(fun q=>u (0,q)+t*u (1,q))∧
    evalLong t (shortToLong 1 u)=t • (fun q=>u (0,q)+t*u (1,q)) := by
  constructor <;> funext q <;> simp [evalLong,shortToLong,Pi.smul_apply,smul_eq_mul] <;>ring

set_option pp.fullNames true
#print axioms rank_five_short_dim
#print axioms rank_five_short_generator
#print axioms short_shift_pair_independent
#print axioms short_shift_eval_affine
end M3Integration
