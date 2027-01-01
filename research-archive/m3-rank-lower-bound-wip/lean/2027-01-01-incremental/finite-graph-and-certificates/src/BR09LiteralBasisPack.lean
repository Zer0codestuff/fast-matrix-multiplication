import BZeroLaurentExpansionPack
import BR09LinearWitnessPack


/- SOURCE R09LiteralLinearBasis.lean -/
namespace M3R09Linear
open M3Laurent
open scoped BigOperators
variable {K:Type*} [Field K] [M3R09Linear.LinearCertificate]

def labelSlot (i:Fin 21):Fin 13:=⟨slotOfLabel i,by unfold slotOfLabel;omega⟩

def freeProduct {x:Fin 3→K} (D:LiteralChart x) (c:ColumnSpec) (i:Fin 21):K:=
  D.bank 0 i c.uIdx*D.bank 1 i c.vIdx*D.bank 2 i c.wIdx

noncomputable def columnScalar {x:Fin 3→K} (D:LiteralChart x) (c:ColumnSpec):K:=by
  classical
  exact ∑i:Fin 21,if labelSlot i=c.owner then freeProduct D c i else 0

noncomputable def actualZ {x:Fin 3→K} (D:LiteralChart x) (j:Nat):K:=
  if j=234 then 1 else (columnSpecs[j]?.map (columnScalar D)).getD 0

theorem slotColumns_owner (i:Fin 13) (c:ColumnSpec) (hc:c∈slotColumns i):c.owner=i:=by
  obtain ⟨u,hu,hc⟩:=List.mem_flatMap.mp hc
  obtain ⟨v,hv,hc⟩:=List.mem_flatMap.mp hc
  obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hc
  rfl

theorem actual_basis_coordinate (x:Fin 3→K) (hx:∀i,x i≠0) (D:LiteralChart x)
    (t:Fin 3) (i:Fin 21) (j:Fin 9):
    D.bank t i j.val=(((basisPairs (3*slotOfLabel i+t.val)).map fun a=>
      eval x (coeff a.2 j.val)*D.bank t i a.1)).sum:=by
  have hs:3*slotOfLabel i+t.val<39:=by
    have hh:slotOfLabel i≤12:=min_le_right _ _
    omega
  exact basis_expansion x (D.bank t i) _ _
    (exact_space_coordinates x (D.bank t i) hx hs j.isLt (D.allowed t i))

theorem list_flatMap_congr_left {A B:Type*} (L:List A) {f g:A→List B}
    (h:∀a∈L,f a=g a):L.flatMap f=L.flatMap g:=by
  induction L with
  | nil=>rfl
  | cons a as ih=>simp [List.flatMap_cons,h a (by simp),ih (fun u hu=>h u (by simp [hu]))]

theorem slot_tensor_expansion (x:Fin 3→K) (hx:∀i,x i≠0) (D:LiteralChart x)
    (i:Fin 21) (u v w:Fin 9):
    D.bank 0 i u.val*D.bank 1 i v.val*D.bank 2 i w.val=
      ((slotColumns (labelSlot i)).map fun c=>eval x (columnCoeff c u.val v.val w.val)*freeProduct D c i).sum:=by
  rw [actual_basis_coordinate x hx D 0 i u,actual_basis_coordinate x hx D 1 i v,
      actual_basis_coordinate x hx D 2 i w]
  rw [list_product_sum]
  unfold slotColumns
  simp only [List.map_flatMap,List.map_map,Function.comp_apply,labelSlot,freeProduct,columnCoeff,
    eval_times x hx]
  -- Three independent scalar-coordinate products, rearranged in their
  -- actual Cartesian-product enumeration.
  congr 1
  apply list_flatMap_congr_left
  intro a ha
  apply list_flatMap_congr_left
  intro b hb
  apply List.map_congr_left
  intro c hc
  simp only [Function.comp_apply]
  ring

end M3R09Linear
#print axioms M3R09Linear.actual_basis_coordinate
#print axioms M3R09Linear.slot_tensor_expansion
