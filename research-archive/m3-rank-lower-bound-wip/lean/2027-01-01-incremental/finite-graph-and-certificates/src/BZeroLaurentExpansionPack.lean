import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.List
import BZeroAffineBasePack


/- SOURCE LaurentTensorExpansion.lean -/
namespace M3R09Linear
open M3Laurent
variable {K:Type*} [Field K]

/-- Evaluation of a sparse row is unchanged when zero coefficient entries
are erased. -/
theorem rowEval_filter_nonempty (x:Fin 3→K) (z:Nat→K) (r:R):
    rowEval x z (r.filter fun t=> !t.2.isEmpty)=rowEval x z r:=by
  induction r with
  | nil=>rfl
  | cons t ts ih=>
    cases he:t.2 with
    | nil=>simp [rowEval,he,eval,ih]
    | cons a b=>simp [rowEval,he,ih]

theorem rowEval_indexed (x:Fin 3→K) (z:Nat→K) (start:Nat) (ps:List P):
    rowEval x z ((List.range' start ps.length).zip ps)=
      (((List.range' start ps.length).zip ps).map fun t=>eval x t.2*z t.1).sum:=by
  generalize (List.range' start ps.length).zip ps=r
  induction r with
  | nil=>rfl
  | cons t ts ih=>simp [rowEval,ih]

theorem eval_basis_target (x:Fin 3→K) (z:Nat→K) (s j:Nat):
    rowEval x z (basisTarget s j)=
    z j-(((spaceAt s).free.zip (spaceAt s).B).map fun t=>eval x (coeff t.2 j)*z t.1).sum:=by
  unfold basisTarget
  simp only [rowEval,unitP,eval_one,one_mul]
  generalize (spaceAt s).free.zip (spaceAt s).B=L
  induction L with
  | nil=>simp [rowEval]
  | cons t ts ih=>
    simp [rowEval,eval_neg] at ih ⊢
    linear_combination ih

theorem basis_expansion (x:Fin 3→K) (z:Nat→K) (s j:Nat)
    (h:rowEval x z (basisTarget s j)=0):
    z j=(((spaceAt s).free.zip (spaceAt s).B).map fun t=>eval x (coeff t.2 j)*z t.1).sum:=by
  rw [eval_basis_target] at h
  exact sub_eq_zero.mp h

/-- Literal list tensor expansion identity: it is distributivity, not a
claim that an arbitrary tensor is factorizable. Each summand keeps an
independent coefficient for its three basis coordinates. -/
theorem list_product_sum
    {A B C:Type*} (L:List A) (M:List B) (N:List C)
    (u:A→K) (v:B→K) (w:C→K):
    ((L.map u).sum)*((M.map v).sum)*((N.map w).sum)=
      (L.flatMap fun a=>M.flatMap fun b=>N.map fun c=>u a*v b*w c).sum:=by
  have hM (a:A):(u a)*((M.map v).sum)*((N.map w).sum)=
      (M.flatMap fun b=>N.map fun c=>u a*v b*w c).sum:=by
    induction M with
    | nil=>simp
    | cons b bs ih=>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.sum_append]
      rw [mul_add,add_mul,ih,List.sum_map_mul_left]
  induction L with
  | nil=>simp
  | cons a as ih=>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.sum_append]
    rw [add_mul,add_mul,ih,hM]

end M3R09Linear
#print axioms M3R09Linear.basis_expansion
#print axioms M3R09Linear.list_product_sum

/- SOURCE R09LiteralChartCore.lean -/
namespace M3R09Linear
open M3Laurent
open scoped BigOperators
variable {K:Type*} [Field K]
abbrev LiteralBank (K:Type*) := Fin 3→Fin 21→Nat→K

def slotOfLabel (i:Fin 21):Nat:=min i.val 12

def sameLane (a b:Fin 9):Prop:=a.val/3=b.val/3∨a.val%3=b.val%3
noncomputable def zeroCount (bank:LiteralBank K) (t:Fin 3) (a b:Fin 9):Nat:=by
  classical
  exact ∑ i:Fin 21,if bank t i a.val=0∧bank t i b.val=0 then 1 else 0

/-- Literal full coordinate chart, preserving the actual assigned label
constraints, exact native coefficient equations and the physical thin
capacity. The latter is not a property of residual rank alone. -/
structure LiteralChart (x:Fin 3→K) where
  bank:LiteralBank K
  allowed:∀t:Fin 3,∀i:Fin 21,∀k:Nat,
    rowEval x (bank t i) (constraintAt (3*slotOfLabel i+t.val) k)=0
  native:∀u v w:Fin 9,
    (∑i:Fin 21,bank 0 i u.val*bank 1 i v.val*bank 2 i w.val)=eval x (nativeCoeff u.val v.val w.val)
  nonzero:∀t:Fin 3,∀i:Fin 21,∃j:Fin 9,bank t i j.val≠0
  thin:∀t:Fin 3,∀a b:Fin 9,a≠b→sameLane a b→zeroCount bank t a b≤13

end M3R09Linear
