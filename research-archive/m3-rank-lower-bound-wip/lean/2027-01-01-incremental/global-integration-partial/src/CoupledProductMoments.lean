import StationNativeInfinity
import ConductorMoments

/-! Native six moments use the product of cubic and mask values.
Inactive labels need not lie on a conic; their cubic values vanish,
so they contribute zero independently of their mask evaluation. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K I X:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable [AddCommGroup X] [Module K X]

theorem native_coupled_product_moments {n:Nat}
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta:Fin 3→K) (pi:(Fin 3→K)→ₗ[K]X) (hpi:pi eta=0)
    (C:Fin 4→MatThree K) (u:Fin 3→Fin 3→K) (s:Fin 3→K)
    (node:I→Option (Fin n)) (t:Fin n→K) (w:I→K)
    (hProd:∀ j k i,T.gamma (C j) i*T.maskLin eta (u k) i=
      match node i with
      | some g=>w i*t g^(j.val+k.val)
      | none=>if j.val=3∧k.val=2 then w i else 0) :
    ∀ (j:Fin 4) (k:Fin 3),(∑ g,t g^(j.val+k.val) • momentBank node (fun i=>w i • pi ((T.V i).mulVec s)) (some g))+
      (if j.val=3∧k.val=2 then momentBank node (fun i=>w i • pi ((T.V i).mulVec s)) none else 0)=0 := by
  intro j k
  let v:I→X:=fun i=>w i • pi ((T.V i).mulVec s)
  let f:I→X:=fun i=>(T.gamma (C j) i*T.maskLin eta (u k) i) • pi ((T.V i).mulVec s)
  have hn:(∑ i,f i)=0:=native_projected_mask_sum h eta pi hpi (C j) (u k) s
  have hg:(∑ g:Option (Fin n),∑ i∈Finset.univ.filter (fun i=>node i=g),f i)=∑ i,f i:=
    Finset.sum_fiberwise Finset.univ node f
  have hefin(g:Fin n):∑ i∈Finset.univ.filter (fun i=>node i=some g),f i=
      t g^(j.val+k.val) • momentBank node v (some g) := by
    rw [momentBank,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [f,v]
    rw [hProd,(Finset.mem_filter.mp hi).2,smul_smul,mul_comm]
  have heinf:∑ i∈Finset.univ.filter (fun i=>node i=none),f i=
      (if j.val=3∧k.val=2 then momentBank node v none else 0) := by
    by_cases hlast:j.val=3∧k.val=2
    · rw [if_pos hlast,momentBank]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [f,v]
      rw [hProd,(Finset.mem_filter.mp hi).2,if_pos hlast]
    · rw [if_neg hlast]
      apply Finset.sum_eq_zero
      intro i hi
      dsimp [f]
      rw [hProd,(Finset.mem_filter.mp hi).2,if_neg hlast,zero_smul]
  rw [Fintype.sum_option,heinf] at hg
  simp_rw [hefin] at hg
  rw [←hg,add_comm] at hn
  exact hn

set_option pp.fullNames true
#print axioms native_coupled_product_moments
end M3Integration
