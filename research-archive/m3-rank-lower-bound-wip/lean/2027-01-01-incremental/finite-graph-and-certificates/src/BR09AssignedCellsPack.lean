import BR09LiteralResidualPack


/- SOURCE R09AssignedCells.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
open scoped BigOperators
open M3R09Linear
variable {K:Type*} [Field K] [M3R09Linear.LinearCertificate]

def assignedIndices (s:Fin 12):List Nat:=
  (![ [0],[1],[2],[3],[4,5],[6,7],[8,9],[10,11],[12],[13,14],[15,16],[17] ]:Fin 12→List Nat) s

def getColumn (j:Nat):ColumnSpec:=columnSpecs[j]?.getD ⟨0,[],[],[],0,0,0⟩
def assignedLabel (s:Fin 12):Fin 21:=Fin.castAdd 9 s

theorem assignedIndices_bound (s:Fin 12) (j:Nat) (hj:j∈assignedIndices s):j<18:=by
  fin_cases s <;>simp [assignedIndices] at hj <;>omega
theorem assign_slot (s:Fin 12):labelSlot (assignedLabel s)=⟨s.val,by omega⟩:=by
  apply Fin.ext
  change min s.val 12=s.val
  omega

theorem assign_slot_unique (s:Fin 12) (i:Fin 21):
    labelSlot i=⟨s.val,by omega⟩↔i=assignedLabel s:=by
  constructor
  · intro h
    have hh:=congrArg Fin.val h
    change min i.val 12=s.val at hh
    apply Fin.ext
    change i.val=s.val
    omega
  · intro he;rw [he,assign_slot]

theorem assignedColumns_exact (s:Fin 12):
    (assignedIndices s).map getColumn=slotColumns ⟨s.val,by omega⟩:=by
  fin_cases s <;>rfl

theorem assignedColumn_owner (s:Fin 12) (j:Nat) (hj:j∈assignedIndices s):
    (getColumn j).owner=⟨s.val,by omega⟩:=by
  apply slotColumns_owner _ _
  rw [←assignedColumns_exact s]
  exact List.mem_map.mpr ⟨j,hj,rfl⟩

theorem assigned_columnScalar (x:Fin 3→K) (D:LiteralChart x) (s:Fin 12) (j:Nat)
    (hj:j∈assignedIndices s):columnScalar D (getColumn j)=freeProduct D (getColumn j) (assignedLabel s):=by
  classical
  simp only [columnScalar,assignedColumn_owner s j hj,assign_slot_unique]
  simp

def assignedCellExpr (s:Fin 12) (u v w:Fin 9):MP:=
  mixedSum ((assignedIndices s).map fun j=>
    times (liftLaurent (columnCoeff (getColumn j) u.val v.val w.val)) (affineMixed (affineAt j)))

theorem assignedCellExpr_eval (x:Fin 3→K) (hx:∀i,x i≠0) (D:LiteralChart x)
    (s:Fin 12) (u v w:Fin 9):
    let y:Fin 3→K:=![actualZ D 47,actualZ D 192,actualZ D 202]
    eval x y (assignedCellExpr s u v w)=
      D.bank 0 (assignedLabel s) u.val*D.bank 1 (assignedLabel s) v.val*D.bank 2 (assignedLabel s) w.val:=by
  dsimp only
  rw [slot_tensor_expansion x hx D (assignedLabel s) u v w,assign_slot,←assignedColumns_exact s]
  simp only [assignedCellExpr,eval_mixedSum,List.map_map,Function.comp_apply,eval_times _ _ hx,
    liftLaurent_eval,affineMixed_eval _ _ hx]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj':j<234:=(assignedIndices_bound s j hj).trans (by decide)
  have hc:j<columnSpecs.length:=by rwa [column_length]
  have hz:=actual_affine x hx D hj'
  have he:getColumn j=columnSpecs[j]:=by simp [getColumn,List.getElem?_eq_getElem hc]
  rw [actualZ_col x D j hc,←he,assigned_columnScalar x D s j hj] at hz
  simp [hz,eval_times _ _ hx,liftLaurent_eval,affineMixed_eval _ _ hx]
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.assignedCellExpr_eval
