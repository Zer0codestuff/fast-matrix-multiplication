import RegularI5GroupMomentRanks
import RegularTwoSimpleSubtotals
/-! A nonzero literal H response group of left dimension one or two
has at least three more labels than its left rank. If the subtotal
has common U line, one simple exchange (d=1) or an exact restricted
three-test tape of length seven (d=2) gives the contradiction. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem I5_right_group_minimum
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I≤21)
    (hAtoms:(cAtoms T).card≤1) (G J:Finset I) (hG:Gᶜ.card=5) (hJG:J⊆G)
    (a s k v:Fin 3→K) (ha:a≠0) (hs:s≠0) (hv:v≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hV:∀ i∉G,(T.V i).mulVec k=0) (hU:∀ i∉G,Matrix.vecMul k (T.U i)=0)
    (hDir:∀ i∈J,(T.V i).mulVec k∈K∙v) (hNZ:∀ i∈J,(T.V i).mulVec k≠0)
    (hExt:∀ i∈G,Matrix.vecMul k (T.U i)≠0)
    (d:ℕ) (hd:1≤d∧d≤2) (C:Fin d→Matrix (Fin 3) (Fin 3) K) (e:Fin d→J)
    (hC:∀ j,(C j).mulVec k=0∧Matrix.vecMul k (C j)=0)
    (hOff:∀ j i,i∈G→i∉J→T.gamma (C j) i=0)
    (hDelta:∀ j l,T.gamma (C j) (e l).val=if j=l then 1 else 0):d+3≤J.card:=by
  classical
  by_contra! hBad
  have hUr:=right_group_Urank_bound hm.1 G J hJG k v hv hV hDir hNZ d C e (fun j=>(hC j).1) hOff hDelta
  have hRank(j:Fin d):Module.finrank K (nativeHeldSubtotal T (fun i=>if i∉G then 0 else T.gamma (C j) i)).range≤1:=by
    have hh:=right_group_subtotal_rank_bound hm.1 G J hJG k (C j) (hC j).2 hU (hOff j)
      ⟨(e j).val,(e j).property,hExt (e j).val (hJG (e j).property)⟩
    omega
  let Cs:=Matrix.vecMulVec a s
  have hCs(i:I)(hi:i∈G):T.gamma Cs i=0:=by
    by_contra hn
    exact (Finset.mem_compl.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))) hi
  have hNonprop(j:Fin d):C j∉K∙Cs:=by
    intro hh
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hh
    have hz:=hDelta j j
    rw [←ht,←MatrixTape.gammaLin_apply,map_smul] at hz
    change t*T.gamma Cs (e j).val=if j=j then 1 else 0 at hz
    rw [hCs (e j).val (hJG (e j).property),mul_zero,if_pos rfl] at hz
    exact zero_ne_one hz
  have hCases:d=1∨d=2:=by omega
  rcases hCases with hd1|hd2
  · subst d
    have hj:(e 0).val∉Gᶜ:=by simpa using hJG (e 0).property
    have hj0:T.gamma (C 0) (e 0).val≠0:=by rw [hDelta,if_pos rfl];exact one_ne_zero
    apply station_simple_group_compression_impossible hm hi hAtoms a s ha hs h3 Gᶜ hG.le hsub (C 0) (hNonprop 0) (e 0).val hj hj0
    have he:(fun j=>if j∈Gᶜ then 0 else T.gamma (C 0) j)=(fun j=>if j∉G then 0 else T.gamma (C 0) j):=by
      funext j;by_cases hj:j∈G <;>simp [hj]
    rw [he]
    exact hRank 0
  · subst d
    let D:Fin 3→Matrix (Fin 3) (Fin 3) K:=![Cs,C 0,C 1]
    have hLI:LinearIndependent K D:=by
      apply Fintype.linearIndependent_iff.mpr
      intro x hx
      have hh(j:Fin 2):x (j.castSucc+1)=0:=by
        have he:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>T.gamma M (e j).val) hx
        rw [←MatrixTape.gammaLin_apply,map_sum] at he
        simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
        rw [←MatrixTape.gammaLin_apply,map_zero,Pi.zero_apply] at he
        change (∑ p:Fin 3,x p*T.gamma (D p) (e j).val)=0 at he
        fin_cases j <;>simpa [Finset.mem_compl,D,Fin.sum_univ_three,hCs _ (hJG (e _).property),hDelta] using he
      have h1:x 1=0:=hh 0
      have h2:x 2=0:=hh 1
      obtain ⟨i,hi'⟩:=Finset.card_pos.mp (show 0<(activeSlice T Cs).card by rw [h3];decide)
      have hn:T.gamma Cs i≠0:=(Finset.mem_filter.mp hi').2
      have he:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>T.gamma M i) hx
      rw [←MatrixTape.gammaLin_apply,map_sum] at he
      simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
      rw [←MatrixTape.gammaLin_apply,map_zero,Pi.zero_apply] at he
      change (∑ p:Fin 3,x p*T.gamma (D p) i)=0 at he
      have he':x 0*T.gamma Cs i=0:=by simpa [Finset.mem_compl,D,Fin.sum_univ_three,h1,h2] using he
      have h0:x 0=0:=(mul_eq_zero.mp he').resolve_right hn
      intro j;fin_cases j <;>assumption
    apply native_three_two_simple_subtotals_impossible hm.1 Gᶜ hG.le D hLI
    · intro i hi'
      exact hCs i (by simpa using hi')
    · intro j
      fin_cases j
      · change Module.finrank K (nativeHeldSubtotal T (fun i=>if i∈Gᶜ then 0 else T.gamma (C 0) i)).range≤1
        have he:(fun j=>if j∈Gᶜ then 0 else T.gamma (C 0) j)=(fun j=>if j∉G then 0 else T.gamma (C 0) j):=by
          funext j;by_cases hj:j∈G <;>simp [hj]
        rw [he]
        exact hRank 0
      · change Module.finrank K (nativeHeldSubtotal T (fun i=>if i∈Gᶜ then 0 else T.gamma (C 1) i)).range≤1
        have he:(fun j=>if j∈Gᶜ then 0 else T.gamma (C 1) j)=(fun j=>if j∉G then 0 else T.gamma (C 1) j):=by
          funext j;by_cases hj:j∈G <;>simp [hj]
        rw [he]
        exact hRank 1

#print axioms I5_right_group_minimum
end M3Atoms
