import CriticalArithmetic

/-! Abstract shared exact-five contradiction.  The physical paired-plane
argument supplies these code identities; this theorem does not impose
any extra physical support bound on a projected tape. -/
namespace M3CriticalFive
open scoped BigOperators
variable {K I:Type*} [Field K] [Fintype I]

theorem submodule_product_mono {A B C D:Submodule K (I→K)} (hA:A≤C) (hB:B≤D) :
    A*B≤C*D := Submodule.mul_le.mpr
      (fun a ha b hb=>Submodule.mul_mem_mul (hA ha) (hB hb))

theorem fiber_section_le (G:Submodule K (I→K)) (x:I→K) (a:K) :
    fiberSection G x a≤G := fun _ h=>(MMRank.mem_coordinateSection.mp h).1

theorem fiber_section_le_top (G:Submodule K (I→K)) (x:I→K) (a:K) :
    fiberSection G x a≤fiberSection (⊤:Submodule K (I→K)) x a :=
  fun _ h=>MMRank.mem_coordinateSection.mpr ⟨Submodule.mem_top,(MMRank.mem_coordinateSection.mp h).2⟩

theorem same_rank_fiber (G:Submodule K (I→K)) (x:I→K) (a:K)
    (h:Module.finrank K (fiberSection G x a)=Module.finrank K G) :
    G=fiberSection G x a :=
  (Submodule.eq_of_le_of_finrank_le (fiber_section_le G x a) h.ge).symm

theorem top_fiber_card_sum (x:I→K) :
    (∑ a:↥(fiberValues x),Nat.card {i // x i=a.val})=Fintype.card I := by
  classical
  have hh:=fiber_sum_rank (⊤:Submodule K (I→K)) x (by simp)
  have he (a:↥(fiberValues x)) :
      Module.finrank K (fiberSection (⊤:Submodule K (I→K)) x a.val)=Nat.card {i // x i=a.val} := by
    change Module.finrank K (MMRank.coordinateSection K (⊤:Submodule K (I→K)) (fiberSet x a.val))=Nat.card {i // x i=a.val}
    rw [← MMRank.coordinateProjection_map_eq_section (⊤:Submodule K (I→K)) (fiberSet x a.val) (fun _ _=>Submodule.mem_top)]
    exact projection_top_rank _
  simp_rw [he] at hh
  rw [finrank_top,Module.finrank_fintype_fun_eq_card] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
theorem one_fiber_chain_product_impossible
    {S R S':Submodule K (I→K)} {x:I→K} (F:GrowthFlag S R x)
    (hI:Fintype.card I=13) (hS':S'≤R) (hp:S*S'=⊤)
    (hd:F.d=2) (a:K) (hsize:Nat.card {i // x i=a}≤8)
    (hG:F.G≤fiberSection (⊤:Submodule K (I→K)) x a) : False := by
  classical
  let s: Set I := (fiberSet x a)ᶜ
  let P:=MMRank.coordinateProjection K s
  have hkill : F.G.map P=⊥ := projection_compl_kills_fiber F.G x a hG
  have hS : S.map P=(powerSpan x F.seed F.d).map P := by
    rw [show S.map P=(F.G⊔powerSpan x F.seed F.d).map P from congrArg (fun E:Submodule K (I→K)=>E.map P) F.span_S,Submodule.map_sup,hkill,bot_sup_eq]
  have hR : R.map P=(powerSpan x F.seed (F.d+1)).map P := by
    rw [show R.map P=(F.G⊔powerSpan x F.seed (F.d+1)).map P from congrArg (fun E:Submodule K (I→K)=>E.map P) F.span_R,Submodule.map_sup,hkill,bot_sup_eq]
  have hle : (⊤:Submodule K (I→K)).map P≤
      (powerSpan x (F.seed*F.seed) (2*F.d)).map P := by
    rw [← hp,show (S*S').map P=S.map P*S'.map P from projection_map_mul_both S S' s]
    rw [hS]
    have hs' := Submodule.map_mono (f:=P) hS'
    rw [hR] at hs'
    apply (submodule_product_mono le_rfl hs').trans
    rw [← projection_map_mul_both]
    apply Submodule.map_mono
    have hh:=powerSpan_mul_le x F.seed F.seed F.d (F.d+1)
    have he:F.d+(F.d+1)-1=2*F.d := by omega
    simpa [he] using hh
  have ha := Submodule.finrank_mono hle
  have hb := projection_finrank_le (powerSpan x (F.seed*F.seed) (2*F.d)) s
  have hc := powerSpan_finrank_le x (F.seed*F.seed) (2*F.d)
  have ht := projection_top_rank (K:=K) s
  have hs : Nat.card s=13-Nat.card {i // x i=a} := by
    change Nat.card {i // ¬x i=a}=13-Nat.card {i // x i=a}
    simp [Nat.card_eq_fintype_card,hI]
  change Module.finrank K ((⊤:Submodule K (I→K)).map P)=Nat.card s at ht
  change Module.finrank K ((powerSpan x (F.seed*F.seed) (2*F.d)).map P)≤_ at hb
  omega

set_option backward.isDefEq.respectTransparency false in
theorem flag_one_in_end_impossible
    {S R:Submodule K (I→K)} {x:I→K} (F:GrowthFlag S R x)
    (hI:Fintype.card I=13) (hR:R*R=⊤) (hk:Module.finrank K F.G=4)
    (h1:(1:I→K)∈F.G) (hsize:∀ a:K,Nat.card {i // x i=a}≤8) : False := by
  classical
  let g : ↥(fiberValues x)→ℕ := fun a=>Module.finrank K (fiberSection F.G x a.val)
  have hs : (∑a,g a)=4 := (fiber_sum_rank F.G x F.invariant).trans hk
  have hloc(a:↥(fiberValues x)):Nat.card {i // x i=a.val}≤3*g a := by
    have hg : 0<g a := fiber_positive_of_one F.G x F.invariant h1 a
    have hg4 : g a≤4 := (Submodule.finrank_mono (fiber_section_le F.G x a.val)).trans hk.le
    let P:=MMRank.coordinateProjection K (fiberSet x a.val)
    have hprod : (R.map P)*(R.map P)=(⊤:Submodule K (I→K)).map P := by
      rw [← projection_map_mul_both,hR]
    have hsq := square_finrank_le_choose (R.map P)
    rw [hprod,projection_top_rank] at hsq
    have hdim := flag_fiber_projection_rank F a
    have hr : Module.finrank K (R.map P)+1≤g a+2 := by
      change Module.finrank K (R.map P)≤g a+1 at hdim
      omega
    exact positive_fiber_square_budget hg hg4 (hsize a.val)
      (hsq.trans (Nat.choose_le_choose 2 hr))
  have hh:=Finset.sum_le_sum (fun a (_:a∈Finset.univ)=>hloc a)
  rw [top_fiber_card_sum,← Finset.mul_sum,hs,hI] at hh
  omega

#print axioms one_fiber_chain_product_impossible
#print axioms flag_one_in_end_impossible
end M3CriticalFive
