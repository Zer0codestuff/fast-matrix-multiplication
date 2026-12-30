import NormalTwoSavingColumns
/-! Choose basis rows from literal saving groups, and classify the
case where their row span has dimension two. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K J:Type*} [Field K] [IsAlgClosed K] [Fintype J]

theorem normal_saving_rows_basis (r:J→Fin 3→K) (d:ℕ)
    (hd:Module.finrank K (Submodule.span K (Set.range r))=d):
    ∃ k:Fin d→J,LinearIndependent K (r ∘ k)∧
      Submodule.span K (Set.range (r ∘ k))=Submodule.span K (Set.range r) := by
  obtain ⟨v,hv,hspan,hli⟩:=Submodule.exists_fun_fin_finrank_span_eq K (Set.range r)
  let e:=finCongr hd.symm
  have hw(i:Fin d):∃ j:J,r j=v (e i):=hv (e i)
  choose k hk using hw
  have he:r∘k=v∘e:=funext hk
  refine ⟨k,?_,?_⟩
  · rw [he]
    exact hli.comp _ e.injective
  · rw [he,Set.range_comp,Equiv.range_eq_univ,Set.image_univ,hspan]

theorem outer_column_line_span_eq (t u r:Fin 3→K) (hu:u≠0)
    (h:K∙t=K∙u):K∙(Matrix.vecMulVec t r)=K∙(Matrix.vecMulVec u r):=by
  obtain ⟨c,hc,he⟩:=scalar_of_equal_line hu h
  rw [he,Matrix.smul_vecMulVec,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]

theorem normal_two_span_common_column
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (s:Fin 3→K)
    (hs:Function.Injective (normalRowEvaluation N s))
    (t r:J→Fin 3→K) (ht:∀ j,t j≠0) (hr:∀ j,r j≠0)
    (hN:∀ j,Matrix.vecMulVec (t j) (r j)∈N)
    (hDistinct:∀ i j,i≠j→K∙r i≠K∙r j)
    (hCard:3≤Fintype.card J)
    (hDim:Module.finrank K (Submodule.span K (Set.range r))=2):
    ∃ u:Fin 3→K,u≠0∧∀ j,K∙t j=K∙u := by
  classical
  obtain ⟨k,hk,hspan⟩:=normal_saving_rows_basis r 2 hDim
  have hki:Function.Injective k:=fun i j he=>hk.injective (congrArg r he)
  have hthird:∃ j:J,j≠k 0∧j≠k 1:=by
    by_contra! h
    have hl:(Finset.univ:Finset J)⊆{k 0,k 1}:=by
      intro j hj
      by_cases he:j=k 0
      · simp [he]
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (h j he)))
    have hp: Fintype.card J≤2:=(by simpa using (Finset.card_le_card hl).trans (Finset.card_le_two (a:=k 0) (b:=k 1)))
    omega
  obtain ⟨j0,hj0,hj1⟩:=hthird
  let rB:=r∘k
  let tB:=t∘k
  have hRep(j:J):∃ c:Fin 2→K,c 0 • Matrix.vecMulVec (tB 0) (rB 0)+
      c 1 • Matrix.vecMulVec (tB 1) (rB 1)=Matrix.vecMulVec (t j) (r j):=by
    have hmem:r j∈Submodule.span K (Set.range rB):=by rw [hspan];exact Submodule.subset_span ⟨j,rfl⟩
    obtain ⟨c,hc⟩:=normal_rankone_expand_of_row_span N s hs tB rB (fun i=>ht (k i)) (fun i=>hr (k i))
      (fun i=>hN (k i)) (t j) (r j) (ht j) (hr j) (hN j) hmem
    rw [Fin.sum_univ_two] at hc
    exact ⟨c,hc⟩
  have hk':LinearIndependent K (![rB 0,rB 1]:Fin 2→Fin 3→K):=by
    convert hk using 1
    funext j;fin_cases j <;>rfl
  obtain ⟨c0,hc0⟩:=hRep j0
  have hline:K∙tB 0=K∙tB 1:=two_saving_directions_shared_column (tB 0) (tB 1) (rB 0) (rB 1)
    (t j0) (r j0) (ht _) (ht _) (hr _) (hr _) (ht _) (hr _) hk' (hDistinct _ _ hj0) (hDistinct _ _ hj1) _ _ hc0
  refine ⟨tB 0,ht _,?_⟩
  intro j
  obtain ⟨c,hc⟩:=hRep j
  exact normal_column_of_two_shared (tB 0) (tB 1) (rB 0) (rB 1) (t j) (r j) (ht _) (ht _) (ht _) (hr _) hline _ _ hc

#print axioms normal_saving_rows_basis
#print axioms normal_two_span_common_column
end M3Foundation
