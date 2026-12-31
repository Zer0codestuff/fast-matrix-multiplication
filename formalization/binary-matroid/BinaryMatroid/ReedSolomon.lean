module

public import BinaryMatroid.SquareCode
public import BinaryMatroid.Parameters
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section
noncomputable section
namespace BinaryMatroid.ReedSolomon
open Module LinearMap Polynomial SquareCode
variable {F : Type} [Field F] {m b k : ℕ}

def evaluate (p : Fin m → F) : F[X] →ₗ[F] Word F m :=
  LinearMap.pi fun i => (aeval (p i)).toLinearMap

theorem at_point (p : Fin m → F) (f : F[X]) (i : Fin m) :
    evaluate p f i = f.eval (p i) := by
  change aeval (p i) f = _
  simp [aeval_def]

def code (p : Fin m → F) (b : ℕ) := (degreeLE F b).map (evaluate p)

theorem zero {p : Fin m → F} (hp : Function.Injective p) (hk : b + k < m)
    (S : Set (Fin m)) (hs : S.ncard ≤ k) (f : F[X]) (hf : f ∈ degreeLE F b)
    (hv : ∀ i ∉ S, evaluate p f i = 0) : f = 0 := by
  classical
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero f
    (f := fun i : ↥(Sᶜ) => p i) (hp.comp Subtype.val_injective)
  · intro i
    rw [← at_point]
    exact hv i i.property
  · rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hn := Set.ncard_compl_add_ncard S
    rw [Nat.card_fin] at hn
    have := natDegree_le_of_degree_le (mem_degreeLE.mp hf)
    omega

theorem dimension {p : Fin m → F} (hp : Function.Injective p) (hb : b < m) :
    finrank F (code p b) = b+1 := by
  have hi : Function.Injective ((evaluate p).comp (degreeLE F b).subtype) := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro f h
    apply Subtype.ext
    apply zero hp (k := 0) hb ∅ (by simp) _ f.property
    intro i _
    exact congrFun h i
  have he := finrank_range_of_inj hi
  rw [range_comp,Submodule.range_subtype] at he
  rw [code,he,← degreeLT_succ_eq_degreeLE,(degreeLTEquiv F (b+1)).finrank_eq,finrank_fin_fun]

theorem square_distance {p : Fin m → F} (hp : Function.Injective p) (hk : b+b+k < m) :
    Far (square (code p b)) k := by
  have incl : square (code p b) ≤ code p (b+b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨f,hf,rfl⟩,_,⟨g,hg,rfl⟩,rfl⟩
    refine ⟨f*g,mem_degreeLE.mpr ?_,?_⟩
    · rw [Nat.cast_add]
      exact (degree_mul_le f g).trans (add_le_add (mem_degreeLE.mp hf) (mem_degreeLE.mp hg))
    · funext i
      simp only [Pi.mul_apply,at_point,eval_mul]
  intro S hs v hv hz
  obtain ⟨f,hf,rfl⟩ := incl hv
  rw [zero hp hk S hs f hf hz,map_zero]

theorem witness {p : Fin m → F} (hp : Function.Injective p) (hk : b+b+k < m) :
    ∃ A : Defect F m (b+1), ∀ s, KWise k (fun x : A.C => s+x.val) := by
  rw [← dimension hp (show b < m by omega)]
  obtain ⟨A,_,_,_,hw⟩ := SquareCode.compile _ (square_distance hp hk)
  exact ⟨A,hw⟩

end BinaryMatroid.ReedSolomon
