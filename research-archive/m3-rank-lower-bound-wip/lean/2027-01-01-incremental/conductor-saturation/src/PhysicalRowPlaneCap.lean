import ThreeConductorFibreClosure
/-! A nonzero physical row annihilator contains at most eight literal
columns, a direct application of the all-field sharp plane bound. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]
theorem MatrixTape.BrentExact.W_row_ann_card_le_eight
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I=21) (c:Fin 3→K) (hc:c≠0) (G:Finset I)
    (hz:∀ i∈G,Matrix.vecMul c (T.W i)=0):G.card≤8:=by
  classical
  let H:Submodule K (Fin 3→K):=(dotLin c).ker
  have hH:Module.finrank K H≤2:=by
    obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hc
    have hr:(dotLin c).range≠⊥:=by
      intro he
      have hh:dotLin c (Pi.single p (1:K))∈(dotLin c).range:=⟨_,rfl⟩
      rw [he,Submodule.mem_bot] at hh
      exact hp (by simpa [dotLin,dotProduct_single_one] using hh)
    have hpos:0<Module.finrank K (dotLin c).range:=by
      by_contra! hbad
      exact hr (Submodule.finrank_eq_zero.mp (by omega))
    have hd:=LinearMap.finrank_range_add_finrank_ker (dotLin c)
    change Module.finrank K (dotLin c).range+Module.finrank K H=Module.finrank K (Fin 3→K) at hd
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
    omega
  have hG (i:I) (hi:i∈G) (p:Fin 3):(fun s=>T.W i s p)∈H:=by
    have he:Matrix.vecMul c (T.W i)=0:=hz i hi
    change dotProduct c (fun s=>T.W i s p)=0
    exact congrFun he p
  exact (h.W_colgroup_small_caps hI H G hG).2 hH

#print axioms MatrixTape.BrentExact.W_row_ann_card_le_eight
end M3Foundation
