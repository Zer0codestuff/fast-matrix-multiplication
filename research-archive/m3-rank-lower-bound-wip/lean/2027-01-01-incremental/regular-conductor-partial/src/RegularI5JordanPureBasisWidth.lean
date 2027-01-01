import RegularI5JordanHalfStationImage
/-! The pure right class is proper because the station image has
rank two and common left direction. Once its width is one, its
sole frame vector lies in the station kernel and the other two
right classes are distinct. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

open Classical in
theorem JordanHalfGroupFrame.pure_width_le_two
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {c:RegularResponseRows h eta z 1 rankOneJordanUnit} {G:Finset I}
    (FR:JordanHalfGroupFrame c G) (a:Fin 3→K)
    (l:Fin 2→K) (hLine:∀ j,jordanStationLeft a (T.W (FR.e j))∈K∙l)
    (hRank:2≤Module.finrank K (selectorDyadMap (fun j=>jordanStationLeft a (T.W (FR.e j))) (fun j=>c.project ((T.V (FR.e j)).mulVec (unitVec 0)))).range)
    (j0:Fin 3):
    (Finset.univ.filter (fun j:Fin 3=>(T.V (FR.e j)).mulVec (unitVec 0)∈K∙(T.V (FR.e j0)).mulVec (unitVec 0))).card≤2:=by
  classical
  let k:=unitVec (K:=K) 0
  let B:=Finset.univ.filter (fun j:Fin 3=>(T.V (FR.e j)).mulVec k∈K∙(T.V (FR.e j0)).mulVec k)
  obtain ⟨j,l',hDist⟩:=rankTwo_common_left_right_span l _ _ hLine hRank
  have hProper:B≠Finset.univ:=by
    intro he
    have hmem(t:Fin 3):(T.V (FR.e t)).mulVec k∈K∙(T.V (FR.e j0)).mulVec k:=
      (Finset.mem_filter.mp (show t∈B by rw [he];simp)).2
    have hV:(T.V (FR.e l')).mulVec k∈K∙(T.V (FR.e j)).mulVec k:=by
      have hh:=same_nonzero_ray _ _ _ (FR.hV j) (FR.hV j0) (hmem j) (Submodule.mem_span_singleton_self _)
      exact ((Submodule.span_singleton_le_iff_mem _ _).mpr hh) (hmem l')
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hV
    apply hDist
    exact Submodule.mem_span_singleton.mpr ⟨t,by rw [←map_smul,ht]⟩
  have hCard:=Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ B,hProper⟩)
  rw [Finset.card_univ,Fintype.card_fin] at hCard
  exact Nat.le_of_lt_succ hCard

#print axioms JordanHalfGroupFrame.pure_width_le_two
end M3Atoms
