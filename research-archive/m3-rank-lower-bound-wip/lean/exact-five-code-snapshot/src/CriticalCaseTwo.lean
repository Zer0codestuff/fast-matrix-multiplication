import CriticalCaseOne

/-! Abstract shared exact-five contradiction.  The physical paired-plane
argument supplies these code identities; this theorem does not impose
any extra physical support bound on a projected tape. -/
namespace M3CriticalFive
open scoped BigOperators
variable {K I:Type*} [Field K] [Fintype I]

set_option backward.isDefEq.respectTransparency false in
theorem localized_end_bound (G:Submodule K (I→K)) (x:I→K)
    (hx:∀ v∈G,x*v∈G) (hk:Module.finrank K G=4)
    (hsize:∀ a:K,Nat.card {i // x i=a}≤8) :
    Module.finrank K ↥(G⊔G*G)≤10 := by
  classical
  let D := fun a:↥(fiberValues x)=>fiberSection G x a.val⊔(fiberSection G x a.val*fiberSection G x a.val)
  let g := fun a:↥(fiberValues x)=>Module.finrank K (fiberSection G x a.val)
  let b := fun a:↥(fiberValues x)=>Module.finrank K (D a)
  have hG:G≤⨆ a,D a := by
    rw [← fiber_iSup G x hx]
    apply iSup_le
    intro a
    exact le_sup_left.trans (le_iSup D a)
  have hG2:G*G≤⨆ a,D a := by
    apply (fiber_square_le G x hx).trans
    apply iSup_le
    intro a
    exact le_sup_right.trans (le_iSup D a)
  have hGsup := Submodule.finrank_mono (sup_le hG hG2)
  have hi := finrank_iSup_le_sum D
  have hsum : ∑a,g a=4 := (fiber_sum_rank G x hx).trans hk
  have h8(a:↥(fiberValues x)):b a≤8 := by
    have hh:=Submodule.finrank_mono (sup_le (fiber_section_le_top G x a.val)
      (fiber_products_supported G x a.val))
    exact hh.trans ((fiber_section_rank_le_card (⊤:Submodule K (I→K)) x a.val).trans (hsize a.val))
  have hb(a:↥(fiberValues x)):b a≤g a+(g a+1).choose 2 := by
    have hh:=Submodule.finrank_add_le_finrank_add_finrank (fiberSection G x a.val)
      (fiberSection G x a.val*fiberSection G x a.val)
    have hs:=square_finrank_le_choose (fiberSection G x a.val)
    change b a≤g a+Module.finrank K (fiberSection G x a.val*fiberSection G x a.val) at hh
    change Module.finrank K (fiberSection G x a.val*fiberSection G x a.val)≤(g a+1).choose 2 at hs
    omega
  exact hGsup.trans (hi.trans (localized_four_budget g b hsum h8 hb))

set_option backward.isDefEq.respectTransparency false in
theorem flag_one_outside_end_impossible
    {S R S':Submodule K (I→K)} {x:I→K} (F:GrowthFlag S R x)
    (hI:Fintype.card I=13) (hS:Module.finrank K S=5)
    (hR:R=S⊔S.map (diagMul x)) (hS':S'≤R) (hp:S*S'=⊤)
    (hk:Module.finrank K F.G=4) (h1:(1:I→K)∈S) (ho:(1:I→K)∉F.G)
    (hsize:∀ a:K,Nat.card {i // x i=a}≤8) : False := by
  let X:=powerSpan x (1:I→K) 2
  have h1x:(1:I→K)∈X := by
    have hh: x^(0:ℕ)*(1:I→K)∈X:=Submodule.subset_span ⟨0,rfl⟩
    simpa using hh
  have hxx:x∈X := by
    have hh: x^(1:ℕ)*(1:I→K)∈X:=Submodule.subset_span ⟨1,rfl⟩
    simpa using hh
  have he : S=F.G⊔(1:Submodule K (I→K)) := by
    rw [Submodule.one_eq_span]
    symm
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le F.G_le ((Submodule.span_singleton_le_iff_mem _ _).mpr h1))
    rw [Submodule.finrank_sup_span_singleton ho,hk,hS]
  have hSX:S≤F.G⊔X := by
    refine le_trans he.le ?_
    rw [Submodule.one_eq_span]
    exact sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ((le_sup_right : X≤F.G⊔X) h1x))
  have hRle:R≤F.G⊔X := by
    refine le_trans hR.le (sup_le hSX ?_)
    rintro _ ⟨v,hv,rfl⟩
    rw [he,Submodule.one_eq_span] at hv
    obtain ⟨g,hg,u,hu,hev⟩:=Submodule.mem_sup.mp hv
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hu
    have h : v=g+c • (1:I→K) := by rw [hc]; exact hev.symm
    have hgood : x*v=x*g+c • x := by rw [h]; funext i; simp [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
    change x*v∈F.G⊔X
    rw [hgood]
    exact Submodule.add_mem_sup (F.invariant g hg) (X.smul_mem c hxx)
  have hmul : X*F.G≤F.G := by
    have hh:=powerSpan_mul_invariant_le F.G x (1:I→K) F.invariant 2
    have hmap : F.G.map (diagMul (1:I→K))=F.G := by
      ext z
      constructor
      · rintro ⟨v,hv,rfl⟩; simpa [diagMul] using hv
      · intro hz; exact ⟨z,hz,by simp [diagMul]⟩
    rw [hmap] at hh
    exact hh
  have hle:S*S'≤(F.G⊔F.G*F.G)⊔X := by
    apply (submodule_product_mono le_rfl (hS'.trans hRle)).trans
    rw [show S*(F.G⊔X)=(F.G⊔(1:Submodule K (I→K)))*(F.G⊔X) from congrArg (fun E:Submodule K (I→K)=>E*(F.G⊔X)) he,Submodule.sup_mul,Submodule.mul_sup,one_mul,Submodule.mul_comm F.G X]
    exact sup_le (sup_le (le_sup_right.trans le_sup_left) (hmul.trans (le_sup_left.trans le_sup_left)))
      (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
  have hh:=Submodule.finrank_mono hle
  rw [hp,finrank_top,Module.finrank_fintype_fun_eq_card,hI] at hh
  have hb := localized_end_bound F.G x F.invariant hk hsize
  have hx := powerSpan_finrank_le x (1:I→K) 2
  have hsup:=Submodule.finrank_add_le_finrank_add_finrank (F.G⊔F.G*F.G) X
  change Module.finrank K X≤2 at hx
  omega

#print axioms localized_end_bound
#print axioms flag_one_outside_end_impossible
end M3CriticalFive
