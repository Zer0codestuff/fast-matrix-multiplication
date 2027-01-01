import H5EvaluationCoefficients
import HinvHomRootFactor

/-! The leading weighted evaluation matrix at infinity has rank
at least two. This avoids changing the affine chart merely to
exclude a possible root there, and is valid over every field. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

def h5InfinityEvaluation {r:Fin 7→Fin 3→F} (D:H5RawFrame r):MatThree F:=
  fun q j=>![shortRow r 1 D.x q,D.Q 0 (2,q),D.Q 1 (2,q)] j

theorem h5_infinity_zero_prefix
    (r:Fin 7→Fin 3→F) (x:Fin 2×Fin 3→F)
    (hx:homogeneousRootFactor 0 1 x∈longNormalBank r):
    (movingHankel6 r).mulVecLin x∈F∙(Pi.single (5:Fin 6) 1) := by
  let v:Fin 6→F:=(movingHankel6 r).mulVecLin x
  refine Submodule.mem_span_singleton.mpr ⟨v 5,?_⟩
  funext j
  change (v 5 • Pi.single (5:Fin 6) (1:F)) j=v j
  by_cases hj:j=5
  · subst j
    simp
  · have hj':j.val<5:=by
      have hh:=j.isLt
      by_contra hn
      apply hj
      apply Fin.ext
      omega
    let k:Fin 5:=⟨j.val,hj'⟩
    have hh:=congrFun (LinearMap.mem_ker.mp hx) k
    change (movingHankel5 r).mulVec (homogeneousRootFactor 0 1 x) k=0 at hh
    rw [homogeneousRootFactor_hankel,zero_mul,one_mul,zero_sub,neg_eq_zero] at hh
    change v (Fin.castLE (by decide:5≤6) k)=0 at hh
    have he:Fin.castLE (by decide:5≤6) k=j:=Fin.ext rfl
    rw [he] at hh
    simp [Pi.single_apply,hj,hh]

theorem preimage_line_finrank_le {X Y:Type*} [AddCommGroup X] [Module F X] [Module.Finite F X]
    [AddCommGroup Y] [Module F Y] (f:X→ₗ[F]Y) (v:Y) (hv:v≠0):
    Module.finrank F ((F∙v).comap f)≤Module.finrank F f.ker+1 := by
  by_cases h:v∈f.range
  · exact le_of_eq (preimage_nonzero_line_finrank f v hv h)
  · have he:(F∙v).comap f=f.ker:=by
      apply le_antisymm
      · intro x hx
        obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hx
        have h0:a=0:=by
          by_contra hn
          apply h
          refine ⟨a⁻¹ • x,?_⟩
          rw [map_smul,←ha,smul_smul,inv_mul_cancel₀ hn,one_smul]
        exact LinearMap.mem_ker.mpr (by rw [←ha,h0,zero_smul])
      · intro x hx
        change f x∈F∙v
        rw [LinearMap.mem_ker.mp hx]
        exact Submodule.zero_mem _
    rw [he]
    omega

theorem h5_infinity_fibre_bound (r:Fin 7→Fin 3→F) (hRank:(movingHankel6 r).rank=5):
    Module.finrank F (longNormalBank r⊓(evalLongHom 0 1).ker:Submodule F (Fin 3×Fin 3→F))≤2 := by
  let E:=(F∙(Pi.single (5:Fin 6) 1)).comap (movingHankel6 r).mulVecLin
  have hh:longNormalBank r⊓(evalLongHom 0 1).ker≤E.map (homogeneousRootFactor 0 1):=by
    intro w hw
    have hw':w∈(homogeneousRootFactor (0:F) 1).range:=by
      rw [homogeneousRootFactor_range_eq_ker _ _ (Or.inr one_ne_zero)]
      exact hw.2
    obtain ⟨x,rfl⟩:=hw'
    exact ⟨x,h5_infinity_zero_prefix r x hw.1,rfl⟩
  have hE:=preimage_line_finrank_le (movingHankel6 r).mulVecLin (Pi.single (5:Fin 6) 1)
    (by intro hz;have he:=congrFun hz 5;simp at he)
  rw [rank_five_short_dim r hRank] at hE
  exact (Submodule.finrank_mono hh).trans ((Submodule.finrank_map_le (f:=homogeneousRootFactor 0 1) (p:=E)).trans hE)

theorem h5_infinity_eval_range {r:Fin 7→Fin 3→F} (D:H5RawFrame r):
    (h5InfinityEvaluation D).mulVecLin.range=(longNormalBank r).map (evalLongHom 0 1) := by
  rw [Matrix.range_mulVecLin,←D.hSpan,Submodule.map_sup,Submodule.map_span,Submodule.map_span]
  rw [←Set.range_comp,←Set.range_comp]
  have hcol(j:Fin 3):(h5InfinityEvaluation D).col j=
      ![shortRow r 1 D.x,fun q=>D.Q 0 (2,q),fun q=>D.Q 1 (2,q)] j:=by
    funext p
    fin_cases j <;> rfl
  have hs:evalLongHom 0 1 ∘ (![shortToLong 0 D.x.val,shortToLong 1 D.x.val]:Fin 2→Fin 3×Fin 3→F)=
    ![0,shortRow r 1 D.x]:=by
    funext j q
    fin_cases j <;> simp [evalLongHom,shortToLong,shortRow]
  have hq:evalLongHom 0 1 ∘ D.Q=fun j q=>D.Q j (2,q):=by
    funext j q
    simp [evalLongHom]
  rw [hs,hq]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨j,rfl⟩
    rw [hcol]
    fin_cases j
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨1,rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨0,rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨1,rfl⟩)
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro z ⟨j,rfl⟩
      fin_cases j
      · exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨0,rfl⟩
    · apply Submodule.span_le.mpr
      rintro z ⟨j,rfl⟩
      fin_cases j
      · exact Submodule.subset_span ⟨1,rfl⟩
      · exact Submodule.subset_span ⟨2,rfl⟩

theorem h5_infinity_rank_ge_two {r:Fin 7→Fin 3→F} (D:H5RawFrame r)
    (hRank:(movingHankel6 r).rank=5) (hLong:Module.finrank F (longNormalBank r)=4):
    2≤(h5InfinityEvaluation D).rank := by
  let N:=longNormalBank r
  let Q:=N⊓(evalLongHom 0 1).ker
  let f: N→ₗ[F](Fin 3→F):=(evalLongHom 0 1).domRestrict N
  have hQ:Q≤N:=inf_le_left
  have hk:f.ker=Q.comap N.subtype:=by
    ext x
    change evalLongHom 0 1 x.val=0 ↔ x.val∈Q
    constructor
    · intro hx;exact ⟨x.property,LinearMap.mem_ker.mpr hx⟩
    · intro hx;exact LinearMap.mem_ker.mp hx.2
  have he:Module.finrank F f.ker=Module.finrank F Q:=by
    rw [hk]
    exact (Submodule.comapSubtypeEquivOfLe hQ).finrank_eq
  have hdim:=f.finrank_range_add_finrank_ker
  rw [he,show Module.finrank F N=4 from hLong] at hdim
  have hg:Module.finrank F Q≤2:=h5_infinity_fibre_bound r hRank
  rw [←Matrix.finrank_range_mulVecLin,h5_infinity_eval_range,←LinearMap.range_domRestrict]
  change 2≤Module.finrank F f.range
  omega

set_option pp.fullNames true
#print axioms h5_infinity_zero_prefix
#print axioms preimage_line_finrank_le
#print axioms h5_infinity_fibre_bound
#print axioms h5_infinity_eval_range
#print axioms h5_infinity_rank_ge_two
end M3Integration
