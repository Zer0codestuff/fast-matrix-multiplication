import RegularI5InactiveCapacity
import RegularJLiteralGeometry
import TraceAnnihilator
/-! Six-dimensional native V mass on a common-column two-plane
and at most five retained V directions after removing an extra.
A literal dual test then isolates the extra U and violates the old
station column point. No projected Sylvester equality is needed. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem native_E2_extra_isolated
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) (a:Fin 3→K)
    (hE:2≤Module.finrank K (rowAggregate E)) (hcol:E≤pointBank a)
    (J:Finset I) (e:I) (he:e∈J) (hsupport:supported T J E)
    (hspan:Module.finrank K (activeV T (J.erase e))≤5):T.U e∈pointBank a:=by
  classical
  have hmass:=row_mass_to_V h J E hsupport
  rw [Fintype.card_fin] at hmass
  let N:=activeV T (J.erase e)
  have heN:T.V e∉N:=by
    intro heN
    have hh:activeV T J≤N:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases heq:i.val=e
      · change T.V i.val∈N;rwa [heq]
      · exact Submodule.subset_span ⟨⟨i.val,Finset.mem_erase.mpr ⟨heq,i.property⟩⟩,rfl⟩
    have hd:=Submodule.finrank_mono hh
    change Module.finrank K N≤5 at hspan
    omega
  have hB:∃ B∈traceAnnihilator N,T.beta B e≠0:=by
    by_contra! hz
    apply heN
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff N (T.V e)).mp
    intro f hf
    obtain ⟨B,hB⟩:=traceDualMap_surjective f
    have hb:B∈traceAnnihilator N:=by change traceDualMap B∈N.dualAnnihilator;rw [hB];exact hf
    rw [←hB]
    exact hz B hb
  obtain ⟨B,hB,hBe⟩:=hB
  have hC:∃ C∈E,T.gamma C e≠0:=by
    by_contra! hz
    have hh:supported T (J.erase e) E:=by
      intro C hC i hi
      by_cases heq:i=e
      · subst i;exact hz C hC
      · apply hsupport C hC i
        intro hi';exact hi (Finset.mem_erase.mpr ⟨heq,hi'⟩)
    have hd:=row_mass_to_V h (J.erase e) E hh
    rw [Fintype.card_fin] at hd
    omega
  obtain ⟨C,hC,hCe⟩:=hC
  have hh:=h.mul_cycleCB C B
  have hsum:(∑ i,(T.beta B i*T.gamma C i)•T.U i)=(T.beta B e*T.gamma C e)•T.U e:=by
    rw [←Finset.sum_subset (Finset.singleton_subset_iff.mpr (Finset.mem_univ e)) (fun i _ hi=>by
      have hne:i≠e:=by simpa using hi
      by_cases hI:i∈J
      · have hb:T.beta B i=0:=by
          change tracePairLin B (T.V i)=0
          rw [tracePairLin_symm]
          exact (mem_traceAnnihilator_iff N B).mp hB _ (Submodule.subset_span ⟨⟨i,Finset.mem_erase.mpr ⟨hne,hI⟩⟩,rfl⟩)
        rw [hb,zero_mul,zero_smul]
      · rw [hsupport C hC i hI,mul_zero,zero_smul])]
    simp
  rw [hsum] at hh
  have hCB:C*B∈pointBank a:=by
    intro j
    rw [show (fun p=>(C*B) p j)=∑ q,B q j•(fun p=>C p q) by funext p;simp [Matrix.mul_apply,Finset.sum_apply,mul_comm]]
    exact Submodule.sum_mem _ (fun j hj=>Submodule.smul_mem _ _ (hcol hC j))
  have hz:= (pointBank a).smul_mem (T.beta B e*T.gamma C e)⁻¹ (hh.symm ▸ hCB)
  rwa [smul_smul,inv_mul_cancel₀ (mul_ne_zero hBe hCe),one_smul] at hz

theorem q5_I5_literal_others_rank_five
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G Z:Finset I) (hG:Gᶜ.card=5)
    (hZG:Z⊆G) (e:I) (he:e∉G)
    (hZ:Z.card≤2) (hprop:∀ j∈Z,∀ i∈Z,T.V i∈K∙T.V j):
    Module.finrank K (activeV T ((Gᶜ∪Z).erase e))≤5:=by
  classical
  by_cases hn:Z.Nonempty
  · obtain ⟨j,hj⟩:=hn
    let H:=insert j (Gᶜ.erase e)
    have hcard:H.card≤5:=by
      have heG:e∈Gᶜ:=Finset.mem_compl.mpr he
      have hh: (Gᶜ.erase e).card=4:=by rw [Finset.card_erase_of_mem heG,hG]
      exact (Finset.card_insert_le _ _).trans (by omega)
    have hle:activeV T ((Gᶜ∪Z).erase e)≤activeV T H:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have hi:=Finset.mem_erase.mp i.property
      rcases Finset.mem_union.mp hi.2 with hiG|hiZ
      · exact Submodule.subset_span ⟨⟨i.val,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hi.1,hiG⟩)⟩,rfl⟩
      · obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp (hprop j hj i.val hiZ)
        change T.V i.val∈activeV T H
        rw [←ht]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j,Finset.mem_insert_self _ _⟩,rfl⟩)
    have hh:=finrank_range_le_card (R:=K) (fun i:H=>T.V i.val)
    rw [Fintype.card_coe] at hh
    exact (Submodule.finrank_mono hle).trans (hh.trans hcard)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.union_empty]
    have heG:e∈Gᶜ:=Finset.mem_compl.mpr he
    have hh:=finrank_range_le_card (R:=K) (fun i:Gᶜ.erase e=>T.V i.val)
    rw [Fintype.card_coe,Finset.card_erase_of_mem heG,hG] at hh
    exact hh.trans (by decide)

#print axioms native_E2_extra_isolated
#print axioms q5_I5_literal_others_rank_five
end M3Atoms
