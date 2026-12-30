module
public import Tapes.Specialize
public import Mathlib.RingTheory.Localization.FractionRing

/-! A common valuation for every coordinate and every polynomial in the coordinates. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

theorem specialize {R : Type} [CommRing R] (f : R →+* L) (g : R →+* K)
    (j : K →+* R) (hj : ∀ a, g (j a) = a) (h : RingHom.ker f ≤ RingHom.ker g) :
    ∃ (O : ValuationSubring L) (ι : K →+* Red O), ∀ p : R, Falls O (f p) (ι (g p)) := by
  let G : f.range →+* K := RingHom.liftOfSurjective f.rangeRestrict f.rangeRestrict_surjective
    ⟨g,by rwa [RingHom.ker_rangeRestrict]⟩
  have E (p : R) : G (f.rangeRestrict p) = g p :=
    RingHom.liftOfSurjective_comp_apply f.rangeRestrict f.rangeRestrict_surjective _ p
  obtain ⟨O,hO,hI⟩ := Ideal.image_subset_nonunits_valuationSubring _ (RingHom.ker_ne_top G)
  let d : R →+* O := (Subring.inclusion hO).comp f.rangeRestrict
  let b := (residue O).comp d
  refine ⟨O,b.comp j,fun p => ?_⟩
  have em : f.rangeRestrict (p-j (g p)) ∈ RingHom.ker G := by
    rw [RingHom.mem_ker, E, map_sub, hj, sub_self]
  have small := hI (show f (p-j (g p)) ∈ f.range.subtype '' (RingHom.ker G : Set f.range)
    from ⟨_,em,rfl⟩)
  have he : b (p-j (g p)) = 0 :=
    (Falls.fixed (O:=O) (d (p-j (g p)))).unique (Falls.ofSmall (O.mem_nonunits_iff.mp small))
  rw [map_sub,sub_eq_zero] at he
  exact ⟨d p,rfl,he⟩

open MvPolynomial
abbrev FreeField (K I : Type) [Field K] := AlgebraicClosure (FractionRing (MvPolynomial I K))

def independent (K I : Type) [Field K] : MvPolynomial I K →+* FreeField K I :=
  (algebraMap (FractionRing (MvPolynomial I K)) (FreeField K I)).comp
    (algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K)))

theorem independent_inj (K I : Type) [Field K] : Function.Injective (independent K I) :=
  (algebraMap (FractionRing (MvPolynomial I K)) (FreeField K I)).injective.comp
    (IsFractionRing.injective _ _)

theorem free_place (x : I → K) :
    ∃ (O : ValuationSubring (FreeField K I)) (ι : K →+* Red O),
      ∀ i, Falls O (independent K I (X i)) (ι (x i)) := by
  obtain ⟨O,ι,h⟩ := specialize (independent K I) (eval x) C (fun _ => eval_C _) (by
    intro p hp
    have e := (independent_inj K I) ((RingHom.mem_ker.mp hp).trans (map_zero _).symm)
    rw [e]; exact zero_mem _)
  exact ⟨O,ι,fun i => by simpa only [eval_X] using h (X i)⟩

open Tapes.Laurent
abbrev Params (A B D : Type) (r : ℕ) := Fin r × (A ⊕ B ⊕ D)

variable {A B D : Type} {r : ℕ}

def product {R : Type} [CommSemiring R] (x : Params A B D r → R) (i : A × B × D) : R :=
  ∑ t, x (t,.inl i.1) * x (t,.inr (.inl i.2.1)) * x (t,.inr (.inr i.2.2))

theorem product_map {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (x : Params A B D r → R) (i : A × B × D) :
    f (product x i) = product (f ∘ x) i := by
  simp only [product,map_sum,map_mul,Function.comp_apply]

theorem present {u : A × B × D → K} (h : rankLE r u) :
    ∃ x : Params A B D r → K, u = product x := by
  obtain ⟨l,hl,e⟩ := h
  let l' := l ++ List.replicate (r-l.length) ((0,0,0) : (A → K) × (B → K) × (D → K))
  have he : l'.length = r := by simp [l']; omega
  suffices hh : ∃ x : Params A B D l'.length → K, u = product x by rw [he] at hh; exact hh
  let f (z : (A → K) × (B → K) × (D → K)) : A ⊕ B ⊕ D → K :=
    Sum.elim z.1 (Sum.elim z.2.1 z.2.2)
  refine ⟨fun i => f (l'.get i.1) i.2,?_⟩
  funext i
  have ha := congrArg (fun L => (L.map (fun p : (A → K) × (B → K) × (D → K) =>
    p.1 i.1 * p.2.1 i.2.1 * p.2.2 i.2.2)).sum) (List.ofFn_get l')
  rw [e]
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def] at ha
  change _ = ∑ t, (l'.get t).1 i.1 * (l'.get t).2.1 i.2.1 * (l'.get t).2.2 i.2.2
  rw [ha]
  simp [l']

theorem border_place {u : A × B × D → K} (h : borderLE r u) :
    ∃ (O : ValuationSubring (FreeField K (Params A B D r))) (ι : K →+* Red O),
      ∀ i, Falls O (product (r:=r) (independent K _ ∘ X) i) (ι (u i)) := by
  let y : Params A B D r → MvPolynomial (Params A B D r) K := X
  let f := MvPolynomial.eval₂Hom (C : K →+* _) (product y)
  let F := (independent K _).comp f
  have hk : RingHom.ker F ≤ RingHom.ker (eval u) := by
    intro P hP
    have E : f P = 0 := (independent_inj K _) ((RingHom.mem_ker.mp hP).trans (map_zero _).symm)
    apply RingHom.mem_ker.mpr
    apply h P
    intro v hv
    obtain ⟨x,rfl⟩ := present hv
    have e := congrArg (eval x) E
    have id : (eval x).comp (C : K →+* _) = RingHom.id K := by ext; simp
    simp only [f,y,map_eval₂Hom,id,product_map,Function.comp_def,eval_X,map_zero] at e
    exact e
  obtain ⟨O,ι,he⟩ := specialize F (eval u) C (fun _ => eval_C _) hk
  refine ⟨O,ι,fun i => ?_⟩
  simpa only [F,f,RingHom.comp_apply,eval₂Hom_X',product_map,eval_X] using he (X i)

end Tapes.Rect
