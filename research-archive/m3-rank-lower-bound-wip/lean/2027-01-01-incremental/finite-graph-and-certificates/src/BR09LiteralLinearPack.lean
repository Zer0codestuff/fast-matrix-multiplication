import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import BR09LiteralBasisPack


/- SOURCE R09LiteralLinearExpansion.lean -/
namespace M3R09Linear
open M3Laurent
open scoped BigOperators
variable {K:Type*} [Field K] [M3R09Linear.LinearCertificate]
theorem indexedColumns_eval (x:Fin 3→K) (z:Nat→K) (u v w start:Nat) (L:List ColumnSpec)
    (g:ColumnSpec→K)
    (hz:∀i:Nat,∀hi:i<L.length,z (start+i)=g L[i]):
    rowEval x z (indexedColumns start u v w L)=
      (L.map fun c=>eval x (columnCoeff c u v w)*g c).sum:=by
  induction L generalizing start with
  | nil=>rfl
  | cons c cs ih=>
    simp only [indexedColumns,rowEval,List.map_cons,List.sum_cons]
    rw [show z start=g c from hz 0 (by simp)]
    rw [ih (start+1) (fun i hi=>by
      have hh:=hz (i+1) (by simpa using hi)
      change z (start+(i+1))=g cs[i] at hh
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh)]

theorem actualZ_col (x:Fin 3→K) (D:LiteralChart x) (j:Nat) (hj:j<columnSpecs.length):
    actualZ D j=columnScalar D columnSpecs[j]:=by
  have he:j≠234:=by rw [column_length] at hj;omega
  simp [actualZ,he,List.getElem?_eq_getElem hj]

theorem sourceRow_eval_formula (x:Fin 3→K) (D:LiteralChart x) (u v w:Fin 9):
    rowEval x (actualZ D) (sourceRow (81*u.val+9*v.val+w.val))=
      ((columnSpecs.map fun c=>eval x (columnCoeff c u.val v.val w.val)*columnScalar D c).sum)-
      eval x (nativeCoeff u.val v.val w.val):=by
  have hu:u.val<9:=u.isLt
  have hv:v.val<9:=v.isLt
  have hw:w.val<9:=w.isLt
  have h1:(81*u.val+9*v.val+w.val)/81=u.val:=by omega
  have h2:(81*u.val+9*v.val+w.val)/9%9=v.val:=by omega
  have h3:(81*u.val+9*v.val+w.val)%9=w.val:=by omega
  simp only [sourceRow,h1,h2,h3,rowEval_filter_nonempty,rowEval_append]
  rw [indexedColumns_eval x _ _ _ _ 0 columnSpecs (columnScalar D)
    (fun j hj=>by simpa using actualZ_col x D j hj)]
  simp [rowEval,actualZ,sub_eq_add_neg]

/-- Swap the sum over columns with the sum over literal tape labels;
each scalar is kept in its own assigned or unassigned station slot. -/
theorem sum_columnScalar_swap (x:Fin 3→K) (D:LiteralChart x) (u v w:Nat) (L:List ColumnSpec):
    (L.map fun c=>eval x (columnCoeff c u v w)*columnScalar D c).sum=
      ∑i:Fin 21,(L.map fun c=>if labelSlot i=c.owner then
        eval x (columnCoeff c u v w)*freeProduct D c i else 0).sum:=by
  classical
  induction L with
  | nil=>simp
  | cons c cs ih=>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib]
    rw [ih]
    congr 1
    unfold columnScalar
    simp [Finset.mul_sum,mul_ite]

theorem list_map_flatMap_sum {A B:Type*} (L:List A) (f:A→List B) (g:B→K):
    ((L.flatMap f).map g).sum=(L.map fun t=>((f t).map g).sum).sum:=by
  induction L with
  | nil=>rfl
  | cons a as ih=>simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

theorem one_slot_sum (x:Fin 3→K) (D:LiteralChart x) (i:Fin 21) (u v w:Nat):
    (columnSpecs.map fun c=>if labelSlot i=c.owner then eval x (columnCoeff c u v w)*freeProduct D c i else 0).sum=
      ((slotColumns (labelSlot i)).map fun c=>eval x (columnCoeff c u v w)*freeProduct D c i).sum:=by
  classical
  unfold columnSpecs
  rw [list_map_flatMap_sum]
  have h (s:Fin 13):
      ((slotColumns s).map fun c=>if labelSlot i=c.owner then eval x (columnCoeff c u v w)*freeProduct D c i else 0).sum=
      if labelSlot i=s then ((slotColumns s).map fun c=>eval x (columnCoeff c u v w)*freeProduct D c i).sum else 0:=by
    by_cases hs:labelSlot i=s
    · rw [if_pos hs]
      congr 1
      apply List.map_congr_left
      intro c hc
      rw [slotColumns_owner s c hc,if_pos hs]
    · rw [if_neg hs]
      have he:(slotColumns s).map (fun c=>if labelSlot i=c.owner then eval x (columnCoeff c u v w)*freeProduct D c i else 0)=
        (slotColumns s).map (fun _=>0):=by
        apply List.map_congr_left
        intro c hc
        rw [slotColumns_owner s c hc,if_neg hs]
      rw [he]
      simp
  simp_rw [h]
  rw [←List.ofFn_eq_map,List.sum_ofFn]
  simp

/-- The full native system in the certificate is exactly satisfied by
the literal chart coefficient vector. Thus its affine solution is not
postulated and no genericity is imposed. -/
theorem actual_source_zero (x:Fin 3→K) (hx:∀i,x i≠0) (D:LiteralChart x) (n:Nat) (hn:n<729):
    rowEval x (actualZ D) (sourceRow n)=0:=by
  let u:Fin 9:=⟨n/81,by omega⟩
  let v:Fin 9:=⟨n/9%9,Nat.mod_lt _ (by decide)⟩
  let w:Fin 9:=⟨n%9,Nat.mod_lt _ (by decide)⟩
  have he:n=81*u.val+9*v.val+w.val:=by dsimp [u,v,w];omega
  rw [he,sourceRow_eval_formula x D, sum_columnScalar_swap]
  simp_rw [one_slot_sum,←slot_tensor_expansion x hx D]
  rw [D.native,sub_self]

theorem actual_affine (x:Fin 3→K) (hx:∀i,x i≠0) (D:LiteralChart x) {j:Nat} (hj:j<234):
    actualZ D j=eval x (affineAt j).c + eval x (affineAt j).u*actualZ D 47+
      eval x (affineAt j).v*actualZ D 192+eval x (affineAt j).w*actualZ D 202:=
  exact_affine_family x (actualZ D) hx (by simp [actualZ]) (actual_source_zero x hx D) hj
end M3R09Linear
#print axioms M3R09Linear.actual_source_zero
#print axioms M3R09Linear.actual_affine
