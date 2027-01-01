import CommutingBlockKernel
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel
/-! Full invertibility of a 2×2 block operator is preserved by block-index
transpose when the original blocks commute. The inverse blocks commute
with every original block, so no determinant or characteristic assumption. -/
namespace M3Foundation
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem commuting_pairBlock_transpose_injective
    (A B C D : Module.End K V)
    (hcomm : ∀ S ∈ ({A,B,C,D} : Set (Module.End K V)),
      ∀ T ∈ ({A,B,C,D} : Set (Module.End K V)), Commute S T)
    (hbij : Function.Bijective (pairBlock A B C D)) :
    Function.Injective (pairBlock A C B D) := by
  let H := pairBlock A B C D
  let e := LinearEquiv.ofBijective H hbij
  let J := e.symm.toLinearMap
  let A' := (LinearMap.fst K V V).comp (J.comp (LinearMap.inl K V V))
  let B' := (LinearMap.fst K V V).comp (J.comp (LinearMap.inr K V V))
  let C' := (LinearMap.snd K V V).comp (J.comp (LinearMap.inl K V V))
  let D' := (LinearMap.snd K V V).comp (J.comp (LinearMap.inr K V V))
  have hHJ (x : V × V) : H (J x)=x := e.apply_symm_apply x
  have hdiag (T : Module.End K V) (hT : T ∈ ({A,B,C,D} : Set (Module.End K V)))
      (x : V × V) : J (T x.1,T x.2)=(T (J x).1,T (J x).2) := by
    apply hbij.1
    change H (J (T x.1,T x.2)) = H (T (J x).1,T (J x).2)
    rw [hHJ,pairBlock_diag_commute_apply A B C D T
      (hcomm T hT A (by simp)) (hcomm T hT B (by simp))
      (hcomm T hT C (by simp)) (hcomm T hT D (by simp)),hHJ]
  have ha' (T : Module.End K V) (hT : T ∈ ({A,B,C,D} : Set (Module.End K V))) (x : V) :
      A' (T x)=T (A' x) := by
    have hh := congrArg Prod.fst (hdiag T hT (x,0))
    change (J (T x,T 0)).1 = T (J (x,0)).1 at hh
    rw [map_zero] at hh
    exact hh
  have hb' (T : Module.End K V) (hT : T ∈ ({A,B,C,D} : Set (Module.End K V))) (x : V) :
      B' (T x)=T (B' x) := by
    have hh := congrArg Prod.fst (hdiag T hT (0,x))
    change (J (T 0,T x)).1 = T (J (0,x)).1 at hh
    rw [map_zero] at hh
    exact hh
  have hc' (T : Module.End K V) (hT : T ∈ ({A,B,C,D} : Set (Module.End K V))) (x : V) :
      C' (T x)=T (C' x) := by
    have hh := congrArg Prod.snd (hdiag T hT (x,0))
    change (J (T x,T 0)).2 = T (J (x,0)).2 at hh
    rw [map_zero] at hh
    exact hh
  have hd' (T : Module.End K V) (hT : T ∈ ({A,B,C,D} : Set (Module.End K V))) (x : V) :
      D' (T x)=T (D' x) := by
    have hh := congrArg Prod.snd (hdiag T hT (0,x))
    change (J (T 0,T x)).2 = T (J (0,x)).2 at hh
    rw [map_zero] at hh
    exact hh
  have h11 (x : V) : A (A' x)+B (C' x)=x := congrArg Prod.fst (hHJ (x,0))
  have h21 (x : V) : C (A' x)+D (C' x)=0 := congrArg Prod.snd (hHJ (x,0))
  have h12 (x : V) : A (B' x)+B (D' x)=0 := congrArg Prod.fst (hHJ (0,x))
  have h22 (x : V) : C (B' x)+D (D' x)=x := congrArg Prod.snd (hHJ (0,x))
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  rintro ⟨x,y⟩ hxy
  change pairBlock A C B D (x,y)=0 at hxy
  have hx : A x+C y=0 := congrArg Prod.fst hxy
  have hy : B x+D y=0 := congrArg Prod.snd hxy
  apply Prod.ext
  · change x=0
    calc
      x = A (A' x)+B (C' x) := (h11 x).symm
      _ = A (A' x)+B (C' x)+(C (A' y)+D (C' y)) := by rw [h21,add_zero]
      _ = A' (A x+C y) + C' (B x+D y) := by
        rw [map_add,map_add,ha' A (by simp),ha' C (by simp),
          hc' B (by simp),hc' D (by simp)]
        abel
      _ = 0 := by simp [hx,hy]
  · change y=0
    calc
      y = C (B' y)+D (D' y) := (h22 y).symm
      _ = C (B' y)+D (D' y)+(A (B' x)+B (D' x)) := by rw [h12,add_zero]
      _ = B' (A x+C y) + D' (B x+D y) := by
        rw [map_add,map_add,hb' A (by simp),hb' C (by simp),
          hd' B (by simp),hd' D (by simp)]
        abel
      _ = 0 := by simp [hx,hy]

#print axioms commuting_pairBlock_transpose_injective
end M3Foundation
