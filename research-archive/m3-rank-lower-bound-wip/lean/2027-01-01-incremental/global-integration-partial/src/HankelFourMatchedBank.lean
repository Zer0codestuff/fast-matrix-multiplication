import MovingHankelRank
import HankelRankone

/-! A pure length-two chain in the short Hankel kernel
forces a matched symmetric Hankel5 physical bank. The right
gauge reverses the chain and negates its middle vector, giving
the exact sign convention in every characteristic. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
variable {F:Type*} [Field F]

def shortPairVector (u v:Fin 3→F):Fin 2×Fin 3→F:=fun j=>if j.1=0 then u j.2 else v j.2

theorem shortPair_hankel_recurrence
    (r:Fin 7→Fin 3→F) (u v:Fin 3→F)
    (h:shortPairVector u v∈(movingHankel6 r).mulVecLin.ker):
    ∀ j:Fin 6,dotProduct (r (Fin.castLE (by decide:6≤7) j)) u+
      dotProduct (r ⟨j.val+1,by omega⟩) v=0 := by
  intro j
  have hh:=congrFun (LinearMap.mem_ker.mp h) j
  simpa [movingHankel6,shortPairVector,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
    Fintype.sum_prod_type,Fin.sum_univ_two,Fin.castLE] using hh

def chainRightGauge (c0 c1 c2:Fin 3→F):MatThree F:=
  fun p q=>![c2 p,-c1 p,c0 p] q

theorem chainRightGauge_col (c0 c1 c2:Fin 3→F):
    (chainRightGauge c0 c1 c2).col 0=c2∧
    (chainRightGauge c0 c1 c2).col 1=-c1∧
    (chainRightGauge c0 c1 c2).col 2=c0 := by
  constructor
  · funext p;rfl
  · constructor <;> funext p <;> rfl

theorem chain_hankel_symmetric_bank
    (r:Fin 7→Fin 3→F) (c0 c1 c2:Fin 3→F)
    (h0:shortPairVector c0 c1∈(movingHankel6 r).mulVecLin.ker)
    (h1:shortPairVector c1 c2∈(movingHankel6 r).mulVecLin.ker):
    ∀ k:Fin 5,movingHankelFiveTests r k*chainRightGauge c0 c1 c2∈hankelBank F := by
  let G:=chainRightGauge c0 c1 c2
  have hA:=shortPair_hankel_recurrence r c0 c1 h0
  have hB:=shortPair_hankel_recurrence r c1 c2 h1
  intro k
  let j:Fin 6:=Fin.castLE (by decide:5≤6) k
  let j':Fin 6:=⟨k.val+1,by omega⟩
  let x0:Fin 7:=Fin.castLE (by decide:5≤7) k
  let x1:Fin 7:=⟨k.val+1,by omega⟩
  let x2:Fin 7:=⟨k.val+2,by omega⟩
  have e01:dotProduct (r x0) (-c1)=dotProduct (r x1) c2:=by
    rw [dotProduct_neg]
    exact neg_eq_of_add_eq_zero_right (hB j)
  have e02:dotProduct (r x0) c0=dotProduct (r x1) (-c1):=by
    rw [dotProduct_neg]
    exact eq_neg_of_add_eq_zero_left (hA j)
  have e11:dotProduct (r x1) (-c1)=dotProduct (r x2) c2:=by
    rw [dotProduct_neg]
    exact neg_eq_of_add_eq_zero_right (hB j')
  have e12:dotProduct (r x1) c0=dotProduct (r x2) (-c1):=by
    rw [dotProduct_neg]
    exact eq_neg_of_add_eq_zero_left (hA j')
  have hentry(p q:Fin 3):(movingHankelFiveTests r k*G) p q=
      dotProduct (r ⟨k.val+p.val,by omega⟩) (G.col q):=rfl
  have hG:=chainRightGauge_col c0 c1 c2
  intro p q p' q' h
  change (movingHankelFiveTests r k*G) p q=(movingHankelFiveTests r k*G) p' q'
  rw [hentry,hentry]
  fin_cases p <;> fin_cases q <;> fin_cases p' <;> fin_cases q' <;>
    simp at h <;> try contradiction
  all_goals first
    | rfl
    | change dotProduct (r x0) (G.col 1)=dotProduct (r x1) (G.col 0);rw [hG.2.1,hG.1,e01]
    | change dotProduct (r x1) (G.col 0)=dotProduct (r x0) (G.col 1);rw [hG.2.1,hG.1,e01]
    | change dotProduct (r x0) (G.col 2)=dotProduct (r x1) (G.col 1);rw [hG.2.2,hG.2.1,e02]
    | change dotProduct (r x1) (G.col 1)=dotProduct (r x0) (G.col 2);rw [hG.2.2,hG.2.1,e02]
    | change dotProduct (r x0) (G.col 2)=dotProduct (r x2) (G.col 0);rw [hG.2.2,hG.1,e02,e11]
    | change dotProduct (r x2) (G.col 0)=dotProduct (r x0) (G.col 2);rw [hG.2.2,hG.1,e02,e11]
    | change dotProduct (r x1) (G.col 1)=dotProduct (r x2) (G.col 0);rw [hG.2.1,hG.1,e11]
    | change dotProduct (r x2) (G.col 0)=dotProduct (r x1) (G.col 1);rw [hG.2.1,hG.1,e11]
    | change dotProduct (r x1) (G.col 2)=dotProduct (r x2) (G.col 1);rw [hG.2.2,hG.2.1,e12]
    | change dotProduct (r x2) (G.col 1)=dotProduct (r x1) (G.col 2);rw [hG.2.2,hG.2.1,e12]

theorem chain_hankel_bank_eq
    (r:Fin 7→Fin 3→F) (c0 c1 c2:Fin 3→F)
    (h0:shortPairVector c0 c1∈(movingHankel6 r).mulVecLin.ker)
    (h1:shortPairVector c1 c2∈(movingHankel6 r).mulVecLin.ker)
    (hLI:LinearIndependent F (movingHankelFiveTests r))
    (hG:(chainRightGauge c0 c1 c2).det≠0):
    Submodule.span F (Set.range fun k:Fin 5=>movingHankelFiveTests r k*chainRightGauge c0 c1 c2)=hankelBank F := by
  let G:=chainRightGauge c0 c1 c2
  let f:MatThree F→ₗ[F]MatThree F:={
    toFun:=fun X=>X*G
    map_add':=fun X Y=>Matrix.add_mul _ _ _
    map_smul':=fun c X=>by rw [Matrix.smul_mul];rfl }
  have hf:Function.Injective f:=by
    intro X Y he
    have hh:=congrArg (fun M:MatThree F=>M*G⁻¹) he
    change X*G*G⁻¹=Y*G*G⁻¹ at hh
    rwa [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG),Matrix.mul_one,
      Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG),Matrix.mul_one] at hh
  have hl:=hLI.map' f (LinearMap.ker_eq_bot.mpr hf)
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro X ⟨k,rfl⟩
    exact chain_hankel_symmetric_bank r c0 c1 c2 h0 h1 k
  · change Module.finrank F (hankelBank F)≤Module.finrank F (Submodule.span F (Set.range (f ∘ movingHankelFiveTests r)))
    rw [hankelBank_finrank,finrank_span_eq_card hl,Fintype.card_fin]

set_option pp.fullNames true
#print axioms shortPair_hankel_recurrence
#print axioms chainRightGauge_col
#print axioms chain_hankel_symmetric_bank
#print axioms chain_hankel_bank_eq
end M3Integration
