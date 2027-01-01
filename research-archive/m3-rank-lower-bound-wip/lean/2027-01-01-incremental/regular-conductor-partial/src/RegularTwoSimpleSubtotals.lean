import RegularNativeThreeSimpleFamily
/-! Two independent simple native subtotals on a three-test space
would give a restricted tape of length at most seven. Unlike a full
exchange, this only needs exactness on the three selected tests. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem native_three_two_simple_subtotals_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (H:Finset I) (hH:H.card≤5) (C:Fin 3→Matrix (Fin 3) (Fin 3) K)
    (hLI:LinearIndependent K C) (hC0:∀ i∉H,T.gamma (C 0) i=0)
    (hRank:∀ j:Fin 2,Module.finrank K (nativeHeldSubtotal T (fun i=>if i∈H then 0 else T.gamma (C ((![(1:Fin 3),2]) j)) i)).range≤1):False:=by
  classical
  let sel:Fin 2→Fin 3:=![1,2]
  have hXY(j:Fin 2):∃ X Y:Matrix (Fin 3) (Fin 3) K,∀ B,
      nativeHeldSubtotal T (fun i=>if i∈H then 0 else T.gamma (C (sel j)) i) B=tracePairLin B Y•X:=
    rank_one_held_subtotal_factor T _ (hRank j)
  choose X Y hXY using hXY
  have hNat(j:Fin 2)(B:Matrix (Fin 3) (Fin 3) K):
      (∑ i∈Hᶜ,(T.beta B i*T.gamma (C (sel j)) i)•T.U i)=tracePairLin B (Y j)•X j:=by
    have he:=hXY j B
    change (∑ i,((if i∈H then 0 else T.gamma (C (sel j)) i)*T.beta B i)•T.U i)=_ at he
    rw [←Finset.sum_subset (Finset.subset_univ Hᶜ) (fun i _ hi=>by
      have hz:i∈H:=by simpa using hi
      simp [hz])] at he
    rw [←he]
    apply Finset.sum_congr rfl
    intro i hi
    have hz:i∉H:=Finset.mem_compl.mp hi
    simp [hz,mul_comm]
  let w:Fin 3→Fin 2→K:=fun p j=>if p=sel j then 1 else 0
  have hSub(p:Fin 3)(B:Matrix (Fin 3) (Fin 3) K):
      (∑ i∈Hᶜ,(T.beta B i*T.gamma (C p) i)•T.U i)=∑ j:Fin 2,(tracePairLin B (Y j)*w p j)•X j:=by
    rw [Fin.sum_univ_two]
    fin_cases p
    · simp [w,sel]
      apply Finset.sum_eq_zero
      intro i hi
      rw [hC0 i (Finset.mem_compl.mp hi),mul_zero,zero_smul]
    · simpa [w,sel] using hNat 0 B
    · simpa [w,sel] using hNat 1 B
  have hb:=native_three_simple_family_bound h H C hLI X Y w hSub
  rw [Fintype.card_fin] at hb
  omega

#print axioms native_three_two_simple_subtotals_impossible
end M3Atoms
