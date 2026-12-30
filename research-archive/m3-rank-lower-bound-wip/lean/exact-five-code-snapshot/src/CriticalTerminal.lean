import CriticalCaseTwo

/-! Abstract shared exact-five contradiction.  The physical paired-plane
argument supplies these code identities; this theorem does not impose
any extra physical support bound on a projected tape. -/
namespace M3CriticalFive
open scoped BigOperators
variable {K I:Type*} [Field K] [Fintype I]

set_option backward.isDefEq.respectTransparency false in
theorem shared_exact_five_impossible
    (S R S':Submodule K (I→K)) (x:I→K)
    (hI:Fintype.card I=13) (hS:Module.finrank K S=5) (h1:(1:I→K)∈S)
    (hR:R=S⊔S.map (diagMul x)) (h6:Module.finrank K R=6)
    (hS':S'≤R) (hp:S*S'=⊤) (hsize:∀ a:K,Nat.card {i // x i=a}≤8) : False := by
  classical
  have hSR:S≤R := hR ▸ le_sup_left
  have hRR:R*R=⊤ := top_unique (hp ▸ submodule_product_mono hSR hS')
  have hd:Module.finrank K R=Module.finrank K S+1 := by omega
  obtain ⟨F⟩:=growth_flag_exists S R x hR hd
  let k := Module.finrank K F.G
  have hkd:k+F.d=5 := F.rank_sum.trans hS
  have hdpos:=F.d_pos
  have hsq:=flag_square_bound F
  rw [hRR,finrank_top,Module.finrank_fintype_fun_eq_card,hI] at hsq
  change 13≤2*F.d+1+k+Module.finrank K (F.G*F.G) at hsq
  by_cases hk:k≤2
  · have hb:=square_finrank_le_choose F.G
    change Module.finrank K (F.G*F.G)≤(k+1).choose 2 at hb
    have hc:=small_end_square_budget hkd hk
    omega
  by_cases hk3:k=3
  · let g:=fun a:↥(fiberValues x)=>Module.finrank K (fiberSection F.G x a.val)
    have hs:(∑a,g a)=3 := (fiber_sum_rank F.G x F.invariant).trans hk3
    by_cases h : ∃ a,g a=3
    · obtain ⟨a,ha⟩:=h
      have hd2:F.d=2 := by omega
      have he:=same_rank_fiber F.G x a.val (ha.trans hk3.symm)
      have hG : F.G≤fiberSection (⊤:Submodule K (I→K)) x a.val := by rw [he];exact fiber_section_le_top _ _ _
      exact one_fiber_chain_product_impossible F hI hS' hp hd2 a.val (hsize a.val) hG
    · have hmax(a:↥(fiberValues x)):g a≤2 := by
        have hh:=Submodule.finrank_mono (fiber_section_le F.G x a.val)
        change g a≤k at hh
        have hn:g a≠3:=fun he=>h ⟨a,he⟩
        omega
      have hb:=fiber_square_rank_bound F.G x F.invariant
      have hc:=split_three_square_budget g hs hmax
      change Module.finrank K (F.G*F.G)≤∑a,(g a+1).choose 2 at hb
      omega
  have hk4:k=4 := by omega
  by_cases hG1:(1:I→K)∈F.G
  · exact flag_one_in_end_impossible F hI hRR hk4 hG1 hsize
  · exact flag_one_outside_end_impossible F hI hS hR hS' hp hk4 h1 hG1 hsize

#print axioms shared_exact_five_impossible
end M3CriticalFive
