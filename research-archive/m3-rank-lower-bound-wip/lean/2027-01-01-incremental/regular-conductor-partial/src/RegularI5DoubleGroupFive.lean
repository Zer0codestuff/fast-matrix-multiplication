import RegularI5GroupCommonKernel
import RegularTwoMapThreeSimple
import RegularTwoSimpleSubtotals
/-! A two-dimensional literal H group cannot have exactly five
labels. Exterior rank at least two already gives two simple native
subtotals. Otherwise the common exterior U line gives V rank≤3,
and the shared native two-dimensional held maps admit at most three
simple summands, contradicting native rank nine. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem I5_right_group_double_five_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G J:Finset I) (hG:Gᶜ.card=5) (hJG:J⊆G) (hJ:J.card=5)
    (a s k v:Fin 3→K) (ha:a≠0) (hs:s≠0) (hv:v≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hV:∀ i∉G,(T.V i).mulVec k=0) (hU:∀ i∉G,Matrix.vecMul k (T.U i)=0)
    (hDir:∀ i∈J,(T.V i).mulVec k∈K∙v) (hNZ:∀ i∈J,(T.V i).mulVec k≠0)
    (hExt:∀ i∈G,Matrix.vecMul k (T.U i)≠0)
    (C:Fin 2→Matrix (Fin 3) (Fin 3) K) (e:Fin 2→J)
    (hC:∀ j,(C j).mulVec k=0∧Matrix.vecMul k (C j)=0)
    (hOff:∀ j i,i∈G→i∉J→T.gamma (C j) i=0)
    (hDelta:∀ j l,T.gamma (C j) (e l).val=if j=l then 1 else 0):False:=by
  classical
  let Cs:=Matrix.vecMulVec a s
  let D:Fin 3→Matrix (Fin 3) (Fin 3) K:=![Cs,C 0,C 1]
  let U:=labelSpan (K:=K) T.U J
  let P:=leftApply (Q:=Fin 3) k
  let L:=U⊓P.ker
  let F:Fin 2→Matrix (Fin 3) (Fin 3) K→ₗ[K]Matrix (Fin 3) (Fin 3) K:=
    fun j=>nativeHeldSubtotal T (fun i=>if i∉G then 0 else T.gamma (C j) i)
  have hUr:=right_group_Urank_bound h G J hJG k v hv hV hDir hNZ 2 C e (fun j=>(hC j).1) hOff hDelta
  have hU3:Module.finrank K U≤3:=by change Module.finrank K U+2≤J.card at hUr;omega
  have hCs(i:I)(hi:i∈G):T.gamma Cs i=0:=by
    by_contra hn
    exact (Finset.mem_compl.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))) hi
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
  have hF(j:Fin 2):(F j).range≤L:=right_group_subtotal_range_le h G J hJG k (C j) (hC j).2 hU (hOff j)
  have hdim:=finrank_map_inf_ker U P
  have hP0:U.map P≠⊥:=by
    intro he
    let i:=e 0
    have hh:P (T.U i.val)∈U.map P:=⟨T.U i.val,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
    rw [he,Submodule.mem_bot] at hh
    exact hExt i.val (hJG i.property) (by simpa [Finset.mem_compl,P,leftApply_eq_vecMul] using hh)
  have hP1:1≤Module.finrank K (U.map P):=Nat.pos_of_ne_zero (fun he=>hP0 (Submodule.finrank_eq_zero.mp he))
  have hL2:Module.finrank K L≤2:=by change Module.finrank K ↥(U⊓P.ker)≤2;omega
  have hF2(j:Fin 2):Module.finrank K (F j).range≤2:=(Submodule.finrank_mono (hF j)).trans hL2
  by_cases hP2:2≤Module.finrank K (U.map P)
  · have hL1:Module.finrank K L≤1:=by change Module.finrank K ↥(U⊓P.ker)≤1;omega
    apply native_three_two_simple_subtotals_impossible h Gᶜ hG.le D hLI
    · intro i hi;exact hCs i (by simpa using hi)
    · intro j
      fin_cases j
      · change Module.finrank K (nativeHeldSubtotal T (fun i=>if i∈Gᶜ then 0 else T.gamma (C 0) i)).range≤1
        have he:(fun j=>if j∈Gᶜ then 0 else T.gamma (C 0) j)=(fun j=>if j∉G then 0 else T.gamma (C 0) j):=by
          funext j;by_cases hj:j∈G <;>simp [hj]
        rw [he]
        exact (Submodule.finrank_mono (hF 0)).trans hL1
      · change Module.finrank K (nativeHeldSubtotal T (fun i=>if i∈Gᶜ then 0 else T.gamma (C 1) i)).range≤1
        have he:(fun j=>if j∈Gᶜ then 0 else T.gamma (C 1) j)=(fun j=>if j∉G then 0 else T.gamma (C 1) j):=by
          funext j;by_cases hj:j∈G <;>simp [hj]
        rw [he]
        exact (Submodule.finrank_mono (hF 1)).trans hL1
  have hPdim:Module.finrank K (U.map P)=1:=by omega
  let p:=P (T.U (e 0).val)
  have hp:p≠0:=by simpa [Finset.mem_compl,p,P,leftApply_eq_vecMul] using hExt (e 0).val (hJG (e 0).property)
  have hpMem:p∈U.map P:=⟨T.U (e 0).val,Submodule.subset_span ⟨e 0,rfl⟩,rfl⟩
  have hPeq:K∙p=U.map P:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hpMem) (by rw [finrank_span_singleton hp,hPdim])
  have hProp(i:I)(hi:i∈J):Matrix.vecMul k (T.U i)∈K∙p:=by
    have hh:P (T.U i)∈U.map P:=⟨T.U i,Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩,rfl⟩
    rw [←hPeq] at hh
    simpa [Finset.mem_compl,P,leftApply_eq_vecMul] using hh
  have hVr:=right_group_Vrank_bound_of_common_Urow h G J hJG k p hp hU hProp (fun i hi=>hExt i (hJG hi)) 2 C e (fun j=>(hC j).2) hOff hDelta
  have hVk:Module.finrank K (groupVKernelBank T J k)≤2:=groupVKernelBank_dim_le_two T J k (by omega) ⟨(e 0).val,(e 0).property,hNZ _ (e 0).property⟩
  let N:=traceAnnihilator (groupVKernelBank T J k)
  have hN:7≤Module.finrank K N:=by
    have hh:=finrank_traceAnnihilator (groupVKernelBank T J k)
    simp only [Fintype.card_fin] at hh
    change 7≤Module.finrank K (traceAnnihilator (groupVKernelBank T J k))
    omega
  have hNF(j:Fin 2):N≤(F j).ker:=right_group_common_kernel h G J hJG (e 0) k v hv hV hDir hNZ (C j) (hC j).1 (hOff j)
  have hCommon(hf:Module.finrank K (F 0).range=2)(hg:Module.finrank K (F 1).range=2):
      (F 1).range≤(F 0).range∧(F 0).ker≤(F 1).ker:=by
    have hEq:(F 0).range=L:=Submodule.eq_of_le_of_finrank_le (hF 0) (by omega)
    have hKer:Module.finrank K (F 0).ker=7:=by
      have hh:=(F 0).finrank_range_add_finrank_ker
      rw [hf,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one] at hh
      omega
    have hNeq:N=(F 0).ker:=Submodule.eq_of_le_of_finrank_le (hNF 0) (by omega)
    exact ⟨hEq.symm ▸ hF 1,hNeq ▸ hNF 1⟩
  obtain ⟨X,Y,w,hXY⟩:=two_map_three_simple_bank (F 0) (F 1) (hF2 0) (hF2 1) hCommon
  let wt:Fin 3→Fin 3→K:=![0,w 0,w 1]
  have hNat(j:Fin 2)(B:Matrix (Fin 3) (Fin 3) K):
      (∑ i∈G,(T.beta B i*T.gamma (C j) i)•T.U i)=F j B:=by
    change (∑ i∈G,(T.beta B i*T.gamma (C j) i)•T.U i)=∑ i,((if i∉G then 0 else T.gamma (C j) i)*T.beta B i)•T.U i
    rw [←Finset.sum_subset (Finset.subset_univ G) (fun i _ hi=>by simp [hi])]
    apply Finset.sum_congr rfl
    intro i hi
    simp [hi,mul_comm]
  have hSub(p:Fin 3)(B:Matrix (Fin 3) (Fin 3) K):
      (∑ i∈(Gᶜ)ᶜ,(T.beta B i*T.gamma (D p) i)•T.U i)=∑ j,(tracePairLin B (Y j)*wt p j)•X j:=by
    rw [compl_compl]
    fin_cases p
    · change (∑ i∈G,(T.beta B i*T.gamma Cs i)•T.U i)=∑ j,(tracePairLin B (Y j)*(0:K))•X j
      simp only [mul_zero,zero_smul,Finset.sum_const_zero]
      apply Finset.sum_eq_zero
      intro i hi
      rw [hCs i hi, mul_zero, zero_smul]
    · exact (hNat 0 B).trans (hXY B).1
    · exact (hNat 1 B).trans (hXY B).2
  have hh:=native_three_simple_family_bound h Gᶜ D hLI X Y wt hSub
  rw [hG,Fintype.card_fin] at hh
  omega

#print axioms I5_right_group_double_five_impossible
end M3Atoms
