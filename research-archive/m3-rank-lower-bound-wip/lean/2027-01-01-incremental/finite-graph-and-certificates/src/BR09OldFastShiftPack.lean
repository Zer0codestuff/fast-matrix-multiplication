import BR09FastSourcePolyPack


/- SOURCE R09OldFastShift.lean -/
namespace M3Graph.R09
open M3MixedLaurent
open M3Graph.R09Loc.Fast
open scoped BigOperators
variable {K:Type*} [Field K]

/-- Negative Laurent exponents are cleared by an explicit common monomial.
Every truncation of an integer exponent is guarded by a nonnegative test.
The fast checker otherwise uses exactly the previously proved prime keys. -/
def shiftKey (n:Nat) (t:Term 3 3):FastTerm:=
  (keyOf (Fin.append (fun i:Fin 3=>Int.toNat (t.1.1 i+(n:ℤ))) t.1.2),t.2)
def shiftPoly (n:Nat) (p:Poly 3 3):FastPoly:=sortPoly (p.map (shiftKey n))
def shiftBound (n:Nat) (p:Poly 3 3):Bool:=
  p.all (fun t=>(List.finRange 3).all (fun i=> decide (0≤t.1.1 i+(n:ℤ))))
def shiftScale (x:Fin 3→K) (n:Nat):K:=∏i,x i^n

theorem shiftScale_ne (x:Fin 3→K) (hx:∀i,x i≠0) (n:Nat):shiftScale x n≠0:=by
  unfold shiftScale
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (hx i))
theorem shiftScale_add (x:Fin 3→K) (m n:Nat):shiftScale x (m+n)=shiftScale x m*shiftScale x n:=by
  simp [shiftScale,pow_add,Finset.prod_mul_distrib]
theorem shiftKey_eval (x y:Fin 3→K) (hx:∀i,x i≠0) (n:Nat) (t:Term 3 3)
    (h:∀i:Fin 3,0≤t.1.1 i+(n:ℤ)):
    termEval (Fin.append x y) (shiftKey n t)=shiftScale x n*evalTerm x y t:=by
  unfold termEval shiftKey evalTerm evalMon shiftScale
  rw [keyEval_of,Fin.prod_univ_add (a:=3) (b:=3)]
  simp only [Fin.append_left,Fin.append_right]
  have he (i:Fin 3):x i^(Int.toNat (t.1.1 i+(n:ℤ)))=x i^(t.1.1 i)*x i^n:=by
    calc
      x i^(Int.toNat (t.1.1 i+(n:ℤ))) =
          x i^((Int.toNat (t.1.1 i+(n:ℤ)):Nat):ℤ) := (zpow_natCast _ _).symm
      _ = x i^(t.1.1 i+(n:ℤ)) := by rw [Int.toNat_of_nonneg (h i)]
      _ = x i^(t.1.1 i)*x i^n := by rw [zpow_add₀ (hx i),zpow_natCast]
  simp_rw [he,Finset.prod_mul_distrib]
  ring

theorem shiftPoly_eval_aux (x y:Fin 3→K) (hx:∀i,x i≠0) (n:Nat) (p:Poly 3 3)
    (h:∀t∈p,∀i:Fin 3,0≤t.1.1 i+(n:ℤ)):
    fastEval (Fin.append x y) (p.map (shiftKey n))=shiftScale x n*eval x y p:=by
  induction p with
  | nil=>simp [fastEval,eval]
  | cons t ts ih=>
    simp only [List.map_cons,fastEval,eval]
    rw [shiftKey_eval x y hx n t (h t (by simp)),ih (fun u hu=>h u (by simp [hu]))]
    ring

theorem shiftPoly_eval (x y:Fin 3→K) (hx:∀i,x i≠0) (n:Nat) (p:Poly 3 3)
    (h:shiftBound n p=true):fastEval (Fin.append x y) (shiftPoly n p)=shiftScale x n*eval x y p:=by
  unfold shiftPoly
  rw [sortPoly_eval]
  apply shiftPoly_eval_aux x y hx n p
  intro t ht i
  have hh:=List.all_eq_true.mp (List.all_eq_true.mp h t ht) i (by simp)
  exact of_decide_eq_true hh
end M3Graph.R09
#print axioms M3Graph.R09.shiftPoly_eval
