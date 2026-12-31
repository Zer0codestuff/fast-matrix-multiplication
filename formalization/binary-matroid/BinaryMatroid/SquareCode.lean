module

public import Mathlib.Data.Set.Finite.Lemmas
public import BinaryMatroid.Uniform

/-! A single linear code with a good Schur square suffices for the compiler. -/
@[expose] public section
noncomputable section
namespace BinaryMatroid.SquareCode
open Module LinearMap Submodule Finset

variable {F : Type} [Field F] {m k : ℕ}

def dual (D : Submodule F (Word F m)) : Submodule F (Word F m) where
  carrier := {x | ∀ v ∈ D, ∑ i, x i * v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy v hv
    simp only [Pi.add_apply,add_mul,sum_add_distrib,hx v hv,hy v hv,add_zero]
  smul_mem' := by
    intro c x hx v hv
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,hx v hv,mul_zero]

def square (D : Submodule F (Word F m)) :=
  span F {z | ∃ u ∈ D, ∃ v ∈ D, z = u*v}

/-- Minimum distance strictly greater than k. -/
def Far (Q : Submodule F (Word F m)) (k : ℕ) :=
  ∀ S : Set (Fin m), S.ncard ≤ k → ∀ v ∈ Q, (∀ i ∉ S, v i = 0) → v = 0

/-- Extend a functional on the coordinate subspace through the quotient by Q. -/
theorem dual_surjective {Q : Submodule F (Word F m)} (h : Far Q k)
    (S : Set (Fin m)) (hs : S.ncard ≤ k) :
    Function.Surjective (fun x : dual Q => restrictWord S x.val) := by
  classical
  intro u
  let V : Submodule F (Word F m) := ⨅ i : ↥(Sᶜ), ker (LinearMap.proj i.val)
  have he (v : Word F m) : v ∈ V ↔ ∀ i ∉ S, v i = 0 := by
    simp [V,mem_iInf,mem_ker]
  have hi : ker (Q.mkQ.comp V.subtype) = ⊥ := by
    apply ker_eq_bot'.mpr
    intro v hv
    exact Subtype.ext (h S hs v.val (Submodule.Quotient.mk_eq_zero _ |>.mp hv)
      ((he v.val).mp v.property))
  obtain ⟨g,hg⟩ := exists_leftInverse_of_injective _ hi
  let f : Word F m →ₗ[F] F := (∑ i : S, u i • (LinearMap.proj i.val : Word F m →ₗ[F] F))
  let p := f.comp (V.subtype.comp (g.comp Q.mkQ))
  let x : Word F m := fun i => p (Pi.basisFun F (Fin m) i)
  have hx : x ∈ dual Q := by
    intro v hv
    have hz : p v = 0 := by
      have hm : Q.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hv
      simp only [p,comp_apply,hm,map_zero]
    have eq := congrArg p ((Pi.basisFun F (Fin m)).sum_repr v)
    rw [hz] at eq
    simpa only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,mul_comm,x] using eq
  refine ⟨⟨x,hx⟩,?_⟩
  funext i
  let e := Pi.basisFun F (Fin m) i.val
  have em : e ∈ V := by
    apply (he e).mpr
    intro j hj
    simp [e,Pi.basisFun_apply,show j ≠ i.val from fun eq => hj (eq ▸ i.property)]
  have ep : g (Q.mkQ e) = (⟨e,em⟩ : V) := LinearMap.congr_fun hg ⟨e,em⟩
  change f ((g (Q.mkQ e)).val) = u i
  rw [ep]
  simp [f,e,LinearMap.sum_apply,Pi.basisFun_apply,Pi.single_apply,← Subtype.ext_iff]

/-- Minimal determining sets give a separating word at each selected coordinate. -/
theorem information (D : Submodule F (Word F m)) :
    ∃ S : Set (Fin m), (∀ v ∈ D, (∀ i ∈ S, v i = 0) → v = 0) ∧
      ∀ i ∈ S, ∃ w ∈ D, w i ≠ 0 ∧ ∀ j ∈ S, j ≠ i → w j = 0 := by
  classical
  let T : Set (Set (Fin m)) := {S | ∀ v ∈ D, (∀ i ∈ S, v i = 0) → v = 0}
  have ht : T.Nonempty := ⟨Set.univ, fun v _ h => funext fun i => h i (Set.mem_univ _)⟩
  obtain ⟨S,hS,hmin⟩ := T.exists_min_image Set.ncard (Set.toFinite _) ht
  refine ⟨S,hS,?_⟩
  intro i hi
  have hlt : S \ {i} ⊂ S :=
    ⟨Set.sdiff_subset,fun h => (h hi).2 rfl⟩
  have hn : ¬ ∀ v ∈ D, (∀ j ∈ S \ {i}, v j = 0) → v = 0 :=
    fun h => (Set.ncard_lt_ncard hlt).not_ge (hmin _ h)
  push Not at hn
  obtain ⟨w,hw,hz,hne⟩ := hn
  refine ⟨w,hw,?_,fun j hj hji => hz j ⟨hj,hji⟩⟩
  intro he
  apply hne
  apply hS w hw
  intro j hj
  by_cases hji : j = i
  · exact hji.symm ▸ he
  exact hz j ⟨hj,hji⟩

theorem shift (D : Submodule F (Word F m)) :
    ∃ s : Word F m, ∀ v ∈ D, s * v ∈ dual D → v = 0 := by
  classical
  obtain ⟨S,hs,hw⟩ := information D
  let s : Word F m := S.indicator 1
  refine ⟨s,fun v hv h => hs v hv ?_⟩
  intro i hi
  obtain ⟨w,hm,hn,hz⟩ := hw i hi
  have eq := h w hm
  rw [sum_eq_single i] at eq
  · simpa [s,hi,hn] using eq
  · intro j _ hji
    by_cases hj : j ∈ S
    · simp [hz j hj hji]
    · simp [s,hj]
  · simp

theorem compile (D : Submodule F (Word F m)) (h : Far (square D) k) :
    ∃ A : Defect F m (finrank F D), A.C = dual (square D) ∧ A.D = D ∧ A.W = dual D ∧
      ∀ s, KWise k (fun x : A.C => s+x.val) := by
  obtain ⟨s,hs⟩ := shift D
  have hi : Function.Injective ((mulLeft F s).comp D.subtype) := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    apply hs x.val x.property
    change s*x.val = 0 at hx
    rw [hx]
    exact zero_mem _
  have dim := finrank_range_of_inj hi
  rw [range_comp,D.range_subtype] at dim
  have sep : Disjoint (D.map (mulLeft F s)) (dual D) := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨v,hv,rfl⟩ hw
    rw [hs v hv hw,map_zero]
  have prod : ∀ x ∈ dual (square D), ∀ v ∈ D, x*v ∈ dual D := by
    intro x hx v hv w hw
    simpa only [Pi.mul_apply,mul_assoc] using
      hx (v*w) (subset_span ⟨v,hv,w,hw,rfl⟩)
  exact ⟨⟨dual (square D),D,dual D,s,rfl,prod,dim,sep⟩,rfl,rfl,rfl,
    code_uniform _ (dual_surjective h)⟩

end BinaryMatroid.SquareCode
