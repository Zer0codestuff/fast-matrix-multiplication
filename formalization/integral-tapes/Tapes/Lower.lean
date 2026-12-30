module
public import Tapes.Matching

/-! Exact geometric border ranks of the full and masked rectangular multiplication tensors. -/
@[expose] public section
noncomputable section
namespace Tapes.Laurent
open Rect
variable {K A B D : Type} [Field K] {n r s : ℕ}

theorem borderLE.mono {u : A × B × D → K} (h : borderLE r u) (hrs : r ≤ s) :
    borderLE s u := by
  intro F hF
  apply h F
  rintro v ⟨l,hl,e⟩
  exact hF v ⟨l,hl.trans hrs,e⟩

theorem borderLE.add_rank {u v : A × B × D → K} (h : borderLE r u) (e : rankLE s v) :
    borderLE (r+s) (u+v) := by
  intro F hF
  let G := MvPolynomial.eval₂Hom (MvPolynomial.C : K →+* MvPolynomial (A × B × D) K)
    (fun i => MvPolynomial.X i + MvPolynomial.C (v i)) F
  have E (w : A × B × D → K) : MvPolynomial.eval w G = MvPolynomial.eval (w+v) F := by
    have id : (MvPolynomial.eval w).comp MvPolynomial.C = RingHom.id K := by ext; simp
    rw [show G = _ from rfl,MvPolynomial.map_eval₂Hom,id]
    simp only [map_add,MvPolynomial.eval_X,MvPolynomial.eval_C]
    rfl
  rw [← E]
  apply h G
  rintro w ⟨l,hl,el⟩
  obtain ⟨k,hk,ek⟩ := e
  rw [E]
  refine hF _ ⟨l++k,by rw [List.length_append]; omega,fun i => ?_⟩
  rw [Pi.add_apply,el,ek,List.map_append,List.sum_append]

theorem fullLower (K : Type) [Field K] [Infinite K] (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 7) :
    ¬ borderLE (3*n) (mm K n false) := by
  intro h
  obtain ⟨O,f,P,H⟩ := fixed_point K n hl hu h
  let _ : Infinite (Red O) := Infinite.of_injective f f.injective
  obtain ⟨_,D,hD⟩ := exceptional H hl hu
  exact (Limit.mk H hD (fun hd => H.exact_reduction hd)).impossible

theorem restore (K : Type) [Field K] (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 4) :
    rankLE 2 (mm K n false - mm K n true) := by
  let x (i : Bit × Fin n) : K := if i.1 = 0 ∧ i.2.val = 0 then 1 else 0
  let y (a : Bit) (i : Fin n × Bit) : K := if i.1.val = 0 ∧ i.2 = a then 1 else 0
  let z (a : Bit) (i : Ax) : K := if i.1 = 0 ∧ i.2 = a then 1 else 0
  refine ⟨[(x,y 0,z 0),(x,y 1,z 1)],le_rfl,?_⟩
  rintro ⟨⟨a,i⟩,⟨j,b⟩,⟨c,d⟩⟩
  rw [Pi.sub_apply,mmEntry _ _ _ hl (by simp; omega),mmEntry _ _ _ hl (by simp; omega)]
  by_cases hi : a = 0 ∧ i.val = 0
  · obtain ⟨rfl,hi⟩ := hi
    have he : i = j ↔ j.val = 0 := by rw [Fin.ext_iff,hi,eq_comm]
    rcases bits b with rfl|rfl <;> rcases bits d with rfl|rfl <;>
      simp [entry,x,y,z,hi,he,eq_comm (a:=(0:Bit)) (b:=c),← ite_and]
  have he : a ≠ 0 ∨ i.val ≠ 0 := by omega
  simp [entry,x,hi,he]

theorem lower (K : Type) [Field K] [Infinite K] (n : ℕ) (m : Bool)
    (hl : 1 ≤ n) (hu : n ≤ if m then 4 else 7)
    {r : ℕ} (h : borderLE r (mm K n m)) : (if m then 3*n-1 else 3*n+1) ≤ r := by
  by_contra hn
  cases m <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hu hn
  · exact fullLower K n hl hu (h.mono (by omega))
  have e := h.add_rank (restore K n hl hu)
  rw [add_sub_cancel] at e
  exact fullLower K n hl (by omega) (e.mono (by omega))

theorem exactInfinite (K : Type) [Field K] [Infinite K] (n : ℕ) (m : Bool)
    (hl : 1 ≤ n) (hu : n ≤ if m then 4 else 7) :
    IsLeast {r | borderLE r (mm K n m)} (if m then 3*n-1 else 3*n+1) :=
  ⟨throughSeven K n m hl hu,fun _ h => lower K n m hl hu h⟩

/-- Geometric border rank is tested over the algebraic closure, even for finite base fields. -/
theorem exactGeometric (K : Type) [Field K] (n : ℕ) (m : Bool)
    (hl : 1 ≤ n) (hu : n ≤ if m then 4 else 7) :
    IsLeast {r | borderLE r (mm (AlgebraicClosure K) n m)} (if m then 3*n-1 else 3*n+1) :=
  exactInfinite (AlgebraicClosure K) n m hl hu

end Tapes.Laurent
