import NativeKoszulFiveTape
/-! Native width amplification is an explicit direct sum of identical
width-one Koszul operators, not a rank-additivity assumption. -/
open scoped BigOperators Matrix
namespace M3Native
variable {K Q : Type*} [Field K] [Fintype Q]

theorem triple5_pairs_distinct (t : Triple5) :
    tLM t≠tLH t ∧ tLM t≠tMH t ∧ tLH t≠tMH t := by
  revert t
  decide

theorem koszulFiveMatrix_entry_sum (C : Fin 5→Matrix (Fin 3) (Fin 3) K)
    (t : Triple5) (p : Fin 3) (a : Pair5) (s : Fin 3) :
    koszulFiveMatrix C (t,p) (a,s)=
      (if a=tMH t then C (tLo t) p s else 0)-
      (if a=tLH t then C (tMid t) p s else 0)+
      (if a=tLM t then C (tHi t) p s else 0) := by
  obtain ⟨h1,h2,h3⟩:=triple5_pairs_distinct t
  unfold koszulFiveMatrix
  dsimp only
  split_ifs with h h' h'' <;> simp_all

theorem nativeKoszulFive_column (C : Fin 5→Matrix (Fin 3) (Fin 3) K)
    (B : Pair5→Matrix (Fin 3) Q K) (t : Triple5) (p : Fin 3) (q : Q) :
    nativeKoszulFive C B t p q =
      (koszulFiveMatrix C).mulVec (fun x=>B x.1 x.2 q) (t,p) := by
  change (∑ s,C (tLo t) p s*B (tMH t) s q)-
    (∑ s,C (tMid t) p s*B (tLH t) s q)+
    (∑ s,C (tHi t) p s*B (tLM t) s q)=_
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  simp_rw [koszulFiveMatrix_entry_sum,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ite_mul,zero_mul,Finset.sum_ite_irrel]
  simp

noncomputable def nativeKoszulFive_range_columns
    (C : Fin 5→Matrix (Fin 3) (Fin 3) K) :
    (nativeKoszulFive (Q:=Q) C).range ≃ₗ[K]
    (Q→(koszulFiveMatrix C).mulVecLin.range) where
  toFun y q := ⟨fun x=>y.val x.1 x.2 q,by
    obtain ⟨B,hB⟩:=y.property
    refine ⟨fun x=>B x.1 x.2 q,?_⟩
    funext x
    rw [← hB,nativeKoszulFive_column]
    rfl⟩
  invFun z := ⟨fun t p q=>(z q).val (t,p),by
    classical
    have he : ∀ q,∃ B,(koszulFiveMatrix C).mulVecLin B=(z q).val :=
      fun q=>(z q).property
    choose B hB using he
    let B' : Pair5→Matrix (Fin 3) Q K := fun a=>Matrix.of (fun s q=>B q (a,s))
    refine ⟨B',?_⟩
    ext t p q
    rw [nativeKoszulFive_column]
    exact congrFun (hB q) (t,p)⟩
  left_inv y := by apply Subtype.ext; rfl
  right_inv y := by funext q; apply Subtype.ext; rfl
  map_add' x y := by funext q; apply Subtype.ext; rfl
  map_smul' a x := by funext q; apply Subtype.ext; rfl

theorem nativeKoszulFive_width_rank (C : Fin 5→Matrix (Fin 3) (Fin 3) K) :
    Module.finrank K (nativeKoszulFive (Q:=Q) C).range=
      Fintype.card Q*(koszulFiveMatrix C).rank := by
  rw [(nativeKoszulFive_range_columns (Q:=Q) C).finrank_eq,Module.finrank_pi_fintype]
  simp [Matrix.finrank_range_mulVecLin,Nat.mul_comm]

#print axioms nativeKoszulFive_column
#print axioms nativeKoszulFive_width_rank
end M3Native
