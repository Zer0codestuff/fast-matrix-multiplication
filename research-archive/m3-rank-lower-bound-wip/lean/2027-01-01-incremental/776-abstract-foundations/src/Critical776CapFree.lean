import CriticalTerminal

/-! Cap4-free replacement in the m1 reduced code. A 7-coordinate
block cannot have rank6 products when one factor has rank≤2, or when
the common rank3 bank is invariant under a nonconstant ratio. The
fibre-size six bound is supplied by the actual thin7 plane capacity,
not an arbitrary coefficient-span-four capacity. -/
open scoped BigOperators
namespace M3Critical776
open M3CriticalFive
variable {K I:Type*} [Field K] [Fintype I] [Nonempty I]

set_option maxHeartbeats 500000 in
theorem rank_two_product_rank_three_le_five
    (S R:Submodule K (I→K)) (hSR:S≤R)
    (h1:(1:I→K)∈S) (hS:Module.finrank K S≤2) (hR:Module.finrank K R≤3):
    Module.finrank K (S*R)≤5:=by
  classical
  by_cases hline:S≤K∙(1:I→K)
  · have hp:S*R≤R:=Submodule.mul_le.mpr (fun x hx y hy=>by
      obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp (hline hx)
      simpa only [smul_mul_assoc,one_mul] using Submodule.smul_mem R c hy)
    exact (Submodule.finrank_mono hp).trans (hR.trans (by decide))
  · have hv:∃ v,v∈S∧v∉K∙(1:I→K):=by
      by_contra! h;exact hline h
    obtain ⟨v,hv,hvout⟩:=hv
    have hv0:v≠0:=by intro he;rw [he] at hvout;exact hvout (Submodule.zero_mem _)
    have hli:LinearIndependent K (![v,1]:Fin 2→I→K):=by
      apply linearIndependent_fin2.mpr
      exact ⟨one_ne_zero,fun c hc=>hvout (Submodule.mem_span_singleton.mpr ⟨c,hc⟩)⟩
    have hEq:Submodule.span K (Set.range (![v,1]:Fin 2→I→K))=(K∙(1:I→K))⊔(K∙v):=by
      rw [sup_comm,←Submodule.span_union];congr 1;ext x;simp
    have hdim:Module.finrank K ↥((K∙(1:I→K))⊔(K∙v))=2:=by
      rw [←hEq,finrank_span_eq_card hli,Fintype.card_fin]
    have hsub:(K∙(1:I→K))⊔(K∙v)≤S:=sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr h1)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
    have hS':S=(K∙(1:I→K))⊔(K∙v):=
      (Submodule.eq_of_le_of_finrank_le hsub (by rw [hdim];exact hS)).symm
    let Q:=R.map (diagMul v)
    have hp:S*R≤R⊔Q:=by
      apply Submodule.mul_le.mpr
      intro x hx y hy
      rw [hS'] at hx
      obtain ⟨x₀,hx₀,x₁,hx₁,he⟩:=Submodule.mem_sup.mp hx
      obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hx₀
      obtain ⟨d,rfl⟩:=Submodule.mem_span_singleton.mp hx₁
      rw [←he,add_mul,smul_mul_assoc,one_mul,smul_mul_assoc]
      apply Submodule.add_mem
      · exact (show R≤R⊔Q from le_sup_left) (Submodule.smul_mem R c hy)
      · apply (show Q≤R⊔Q from le_sup_right)
        apply Submodule.smul_mem
        exact ⟨y,hy,rfl⟩
    have hQ:Module.finrank K Q≤Module.finrank K R:=map_diagonal_finrank_le R v
    have hVQ:v∈Q:=⟨1,hSR h1,by change v*1=v;rw [mul_one]⟩
    have hInt:1≤Module.finrank K ↥(R⊓Q):=by
      have hh:=Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (show v∈R⊓Q from ⟨hSR hv,hVQ⟩))
      rw [finrank_span_singleton hv0] at hh
      exact hh
    have hh:=Submodule.finrank_sup_add_finrank_inf_eq R Q
    have hmono:=Submodule.finrank_mono hp
    omega

set_option maxHeartbeats 500000 in
theorem seven_block_capfour_free
    (S T R:Submodule K (I→K)) (x:I→K)
    (hI:Fintype.card I=7) (hR:Module.finrank K R=3)
    (hSR:S≤R) (hTR:T≤R) (h1S:(1:I→K)∈S) (h1T:(1:I→K)∈T)
    (hprod:6≤Module.finrank K (S*T))
    (hx:T.map (diagMul x)≤R)
    (hsize:∀ a:K,Nat.card {i // x i=a}≤6):False:=by
  classical
  have hS:Module.finrank K S=3:=by
    have hle:=Submodule.finrank_mono hSR
    by_contra hn
    have hb:=rank_two_product_rank_three_le_five S R hSR h1S (by omega) hR.le
    have hp:=Submodule.finrank_mono (submodule_product_mono (le_refl S) hTR)
    omega
  have hT:Module.finrank K T=3:=by
    have hle:=Submodule.finrank_mono hTR
    by_contra hn
    have hb:=rank_two_product_rank_three_le_five T R hTR h1T (by omega) hR.le
    have hp:=Submodule.finrank_mono (submodule_product_mono (le_refl T) hSR)
    rw [Submodule.mul_comm T S] at hp
    omega
  have hSe:S=R:=Submodule.eq_of_le_of_finrank_le hSR (by omega)
  have hTe:T=R:=Submodule.eq_of_le_of_finrank_le hTR (by omega)
  rw [hSe,hTe] at hprod
  rw [hTe] at hx
  have hInv:∀ v∈R,x*v∈R:=fun v hv=>hx ⟨v,hv,rfl⟩
  let g:=fun a:↥(fiberValues x)=>Module.finrank K (fiberSection R x a.val)
  have hsum:(∑a,g a)=3:=(fiber_sum_rank R x hInv).trans hR
  have hmax (a:↥(fiberValues x)):g a≤2:=by
    have hle:=Submodule.finrank_mono (fiber_section_le R x a.val)
    change g a≤Module.finrank K R at hle
    by_contra hn
    have he:g a=3:=by omega
    have hEq:=same_rank_fiber R x a.val (he.trans hR.symm)
    have hone:(1:I→K)∈fiberSection R x a.val:=hEq ▸ hSR h1S
    have hall(i:I):x i=a.val:=by
      by_contra hi
      have hz: (1:I→K) i=0:=(MMRank.mem_coordinateSection.mp hone).2 i hi
      exact one_ne_zero hz
    let e:I≃{i // x i=a.val}:=⟨fun i=>⟨i,hall i⟩,Subtype.val,fun _=>rfl,fun i=>Subtype.ext rfl⟩
    have hc:=Nat.card_congr e
    rw [Nat.card_eq_fintype_card,hI] at hc
    have hs:=hsize a.val
    omega
  have hb:=fiber_square_rank_bound R x hInv
  have hc:=split_three_square_budget g hsum hmax
  change Module.finrank K (R*R)≤∑a,(g a+1).choose 2 at hb
  omega

#print axioms rank_two_product_rank_three_le_five
#print axioms seven_block_capfour_free
end M3Critical776
