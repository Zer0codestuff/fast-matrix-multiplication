import NativeFiveStrict
/-! Weak ordinary coefficient span four ≤7, from the strict native
five-dimensional lower only (no equality14 classification). -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem literalWeakFourCapacity_W
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I≤21) (L:Finset I)
    (hL:Module.finrank K (labelSpan (K:=K) T.W L)≤4) :
    L.card≤7 := by
  classical
  by_contra! hbig
  let N:=labelSpan (K:=K) T.W L
  let E:=N.dualAnnihilator.comap
    (traceLinearMap : Matrix (Fin 3) (Fin 3) K→ₗ[K]Module.Dual K (Matrix (Fin 3) (Fin 3) K))
  have hemap:E.map traceLinearMap=N.dualAnnihilator := by
    apply Submodule.map_comap_eq_self
    rw [LinearMap.range_eq_top.mpr traceLinearMap_surjective]
    exact le_top
  have hedim := (Submodule.equivMapOfInjective traceLinearMap
    (show Function.Injective (traceLinearMap : Matrix (Fin 3) (Fin 3) K→ₗ[K]Module.Dual K (Matrix (Fin 3) (Fin 3) K))
      from tracePairLin_injective) E).finrank_eq
  rw [hemap] at hedim
  have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq N
  simp only [Module.finrank_matrix,Module.finrank_self,mul_one,Fintype.card_fin] at hdim
  have hE5 : 5≤Module.finrank K E:=by change Module.finrank K N≤4 at hL; omega
  obtain ⟨v,hv⟩:=exists_linearIndependent_of_le_finrank (R:=K) (M:=E) (n:=5) hE5
  let E0:=(Submodule.span K (Set.range v)).map E.subtype
  have hE0 : Module.finrank K E0=5 := by
    rw [← (Submodule.equivMapOfInjective E.subtype Subtype.val_injective _).finrank_eq,finrank_span_eq_card hv,Fintype.card_fin]
  have hE0E:E0≤E:=by rintro C ⟨x,hx,rfl⟩; exact x.property
  let G:=Finset.univ\L
  have hG:supported T G E0 := by
    intro C hC i hi
    have hiL : i∈L := by simpa [G] using hi
    have hh : T.W i∈N:=Submodule.subset_span ⟨⟨i,hiL⟩,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mp (hE0E hC) _ hh
  have h14:=native_five14 h (by simp) G E0 hG hE0
  have hGc : G.card=Fintype.card I-L.card := by
    rw [show G=Finset.univ\L from rfl,Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ L),Finset.card_univ]
  omega

#print axioms literalWeakFourCapacity_W
end M3Native
