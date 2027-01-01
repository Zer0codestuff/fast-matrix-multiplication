import FullPointFiveCapacity

/-! Transposed actual physical fullpoint capacities in the literal U
bank. The exact already verified rowbank bounds transfer via reverse
and rotate, with no arbitrary coefficient-span-four assumption. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3SharpPlane
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem fullpointU_four666 {T:Tape} (h:T.BrentExact) (a:V) (ha:a≠0)
    (E:Submodule K M) (hpoint:pointBank a≤E) (h4:Module.finrank K E≤4)
    (G:Finset (Fin 21)) (hG:∀i∈G,T.U i∈E):G.card≤5:=by
  classical
  let tr:=Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K
  let L:=E.map tr.toLinearMap
  have hL:rowOnlyBank (K∙a)≤L:=by
    intro X hM
    have he:X.transpose∈pointBank a:=hM
    exact ⟨X.transpose,hpoint he,Matrix.transpose_transpose X⟩
  have hdim:Module.finrank K L≤4:=by
    have he:=(Submodule.equivMapOfInjective tr.toLinearMap tr.injective E).finrank_eq
    change Module.finrank K E=Module.finrank K L at he
    rw [←he]
    exact h4
  exact exact_fullrow_four_capacity h.reverse.rotate (by simp) a ha L hL hdim G
    (fun i hi=>⟨T.U i,hG i hi,rfl⟩)

theorem fullpointU_five666 {T:Tape} (h:T.BrentExact) (a:V) (ha:a≠0)
    (E:Submodule K M) (hpoint:pointBank a≤E) (h5:Module.finrank K E≤5)
    (G:Finset (Fin 21)) (hG:∀i∈G,T.U i∈E):G.card≤8:=by
  classical
  let tr:=Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K
  let L:=E.map tr.toLinearMap
  have hL:rowOnlyBank (K∙a)≤L:=by
    intro X hM
    have he:X.transpose∈pointBank a:=hM
    exact ⟨X.transpose,hpoint he,Matrix.transpose_transpose X⟩
  have hdim:Module.finrank K L≤5:=by
    have he:=(Submodule.equivMapOfInjective tr.toLinearMap tr.injective E).finrank_eq
    change Module.finrank K E=Module.finrank K L at he
    rw [←he]
    exact h5
  exact exact_fullrow_five_capacity h.reverse.rotate (by simp) a ha L hL hdim G
    (fun i hi=>⟨T.U i,hG i hi,rfl⟩)

#print axioms fullpointU_four666
#print axioms fullpointU_five666
end M3Odd222
