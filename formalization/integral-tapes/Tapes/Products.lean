module
public import Tapes.SampleCount

/-! Three simple products per width index and the two systems of column relations. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix Module
abbrev Terms (n : ℕ) := Fin 3 × Fin n
variable {n d : ℕ}

structure Batch (K : Type) (n : ℕ) where
  a : Ax → Terms n → K
  b : Matrix (Lane n) (Terms n) K
  c : Matrix (Lane n) (Terms n) K

def target (K : Type) [Field K] (n : ℕ) : Slices K (Lane n) (Lane n) :=
  fun x => Matrix.of fun i j =>
    if i.1 = x.1 ∧ i.2 = j.2 ∧ j.1 = x.2 then 1 else 0

def Large (G : Slices K (Lane n) J) :=
  ∀ d, 2 * finrank K (Piece G d) ≤ n*(d+1)*(d+6)

namespace Batch
variable (P : Batch K n)
def flip : Batch K n := ⟨fun x => P.a x.swap,P.c,P.b⟩
omit [Field K] in
theorem flip_flip : P.flip.flip = P := rfl
def cols : Slices K (Lane n) (Terms n) := fun x => Matrix.of fun i t => P.a x t * P.b i t
def total : Slices K (Lane n) (Lane n) := fun x => P.cols x * P.cᵀ
theorem total_apply (x : Ax) (i j : Lane n) :
    P.total x i j = ∑ t, P.a x t * P.b i t * P.c j t := by
  simp only [total,Matrix.mul_apply,cols,Matrix.of_apply,transpose_apply]
theorem flip_total (x : Ax) : P.flip.total x = (P.total x.swap)ᵀ := by
  ext i j
  rw [P.flip.total_apply,transpose_apply,P.total_apply]
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem contains (d : ℕ) : rels P.total d ≤ rels P.cols d := by
  apply eliminates
  intro b j
  have e : rowRel P.total b j = ∑ t, P.c j t • rowRel P.cols b t := by
    simp only [rowRel,total,Matrix.mul_apply,transpose_apply,sum_smul,Finset.smul_sum,smul_smul]
    rw [sum_comm (t:=univ) (f:=fun t x =>
      ∑ i, (P.c j t * P.cols x i t) • atom x b i)]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    simp only [mul_comm]
  rw [e]
  exact Rel.sum _ fun _ _ => .smul _ (.row _ _)

def Approaches (O : ValuationSubring L) (Q : Batch L n) :=
  ∀ x i j, Falls O (Q.total x i j) (target (Red O) n x i j)

theorem Approaches.flip {Q : Batch L n} (h : Approaches O Q) : Approaches O Q.flip := by
  intro x i j
  rw [flip_total,transpose_apply]
  have e : target (Red O) n x i j = target (Red O) n x.swap j i := by
    simp only [target,Matrix.of_apply,Prod.fst_swap,Prod.snd_swap]
    simp only [eq_comm (a:=i.2),and_comm,and_assoc,and_left_comm]
  rw [e]
  exact h _ _ _

theorem initial {Q : Batch L n} (h : Approaches O Q) (d : ℕ) :
    rels (target (Red O) n) d ≤ red O (rels Q.cols d) :=
  le_trans (rels_red h d) (red_mono (Q.contains d))
end Batch

open Tapes.Laurent MvPolynomial
abbrev Inputs (n : ℕ) := Params (Lane n) (Fin n × Bit) Ax (3*n)
abbrev Ambient (K : Type) [Field K] (n : ℕ) := FreeField K (Inputs n)

def pack (v : Inputs n → K) : Batch K n where
  a x t := v (finProdFinEquiv t,.inr (.inr x))
  b := Matrix.of fun i t => v (finProdFinEquiv t,.inl i)
  c := Matrix.of fun j t => v (finProdFinEquiv t,.inr (.inl j.swap))

def unpack (P : Batch K n) : Inputs n → K := fun ⟨t,z⟩ =>
  let u := finProdFinEquiv.symm t
  Sum.elim (fun i => P.b i u) (Sum.elim (fun j => P.c j.swap u) (fun x => P.a x u)) z

theorem pack_total (v : Inputs n → K) (x : Ax) (i j : Lane n) :
    (pack v).total x i j = product v (i,j.swap,x) := by
  rw [Batch.total_apply,product]
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun t => ?_
  simp only [pack,Matrix.of_apply]
  ac_rfl

def generic (K : Type) [Field K] (n : ℕ) : Batch (Ambient K n) n :=
  pack (independent K _ ∘ X)

theorem generic_ne (K : Type) [Field K] (x : Ax) (t : Terms n) : (generic K n).a x t ≠ 0 := by
  intro h
  exact X_ne_zero (R:=K) _ (independent_inj K (Inputs n) (h.trans (map_zero _).symm))

theorem generic_to (P : Batch K n) :
    ∃ (O : ValuationSubring (Ambient K n)) (f : K →+* Red O),
      (∀ x i t, Falls O ((generic K n).cols x i t) (f (P.cols x i t))) ∧
      (∀ x i t, Falls O ((generic K n).flip.cols x i t) (f (P.flip.cols x i t))) := by
  obtain ⟨O,f,h⟩ := free_place (unpack P)
  refine ⟨O,f,?_⟩
  have h' (x : Ax) (t : Terms n) :
      Falls O ((generic K n).a x t) (f (P.a x t)) := by
    simpa [generic,pack,unpack] using h (finProdFinEquiv t,.inr (.inr x))
  constructor
  · intro x i t
    have eb : Falls O ((generic K n).b i t) (f (P.b i t)) := by
      simpa [generic,pack,unpack] using h (finProdFinEquiv t,.inl i)
    simpa only [Batch.cols,Matrix.of_apply,map_mul] using (h' x t).mul eb
  intro x i t
  have ec : Falls O ((generic K n).c i t) (f (P.c i t)) := by
    simpa [generic,pack,unpack] using h (finProdFinEquiv t,.inr (.inl i.swap))
  simpa only [Batch.cols,Batch.flip,Matrix.of_apply,map_mul] using (h' x.swap t).mul ec


def exampleBatch (K : Type) [Field K] (n : ℕ) : Batch K n where
  a x t := if x = Sample.letter t.1 then 1 else 0
  b := Matrix.of fun i t => if i.2 = t.2 then Sample.scale K t.1 i.1 else 0
  c := 0

theorem example_map (f : K →+* L) (x : Ax) (i : Lane n) (t : Terms n) :
    f ((exampleBatch K n).cols x i t) = Sample.packet L n x i t := by
  simp only [exampleBatch,Batch.cols,Matrix.of_apply,Sample.packet,Sample.scale,
    ite_mul,one_mul,zero_mul,ite_and]
  split_ifs <;> simp

theorem generic_large (K : Type) [Field K] (n : ℕ) :
    Large (generic K n).cols ∧ Large (generic K n).flip.cols := by
  obtain ⟨O,f,h,_⟩ := generic_to (exampleBatch K n)
  obtain ⟨O',g,_,k⟩ := generic_to (exampleBatch K n).flip
  simp only [Batch.flip_flip,example_map] at h k
  constructor
  · intro d
    exact (Nat.mul_le_mul_left 2 (dim_red_quot h d)).trans (Sample.count (Red O) n d)
  intro d
  exact (Nat.mul_le_mul_left 2 (dim_red_quot k d)).trans (Sample.count (Red O') n d)

theorem generic_place (K : Type) [Field K] (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 7)
    (h : borderLE (3*n) (mm K n false)) :
    ∃ (O : ValuationSubring (Ambient K n)) (_ : K →+* Red O),
      Batch.Approaches O (generic K n) := by
  obtain ⟨O,f,H⟩ := border_place h
  refine ⟨O,f,fun x i j => ?_⟩
  rw [generic,pack_total]
  have z := H (i,j.swap,x)
  rw [mmEntry K n false hn hu] at z
  simpa only [target,Matrix.of_apply,entry,Prod.fst_swap,Prod.snd_swap,Bool.false_and,
    Bool.not_false,Bool.and_true,Bool.and_eq_true,beq_iff_eq,and_assoc,apply_ite f,map_one,map_zero]
    using z

end Tapes.Rect
