import GaleSubgroupRank

/-! Dimension consequence of the elementary two-dyad split. At most
one coordinate direction of the normalized 4D physical test plane
is lost by projection to X,Y,K. Two two-label classes would supply
two independent kernel selectors, so m=4 is impossible. The m=3
case leaves a nonzero pure-Z normalized tester for the physical
support contradiction. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Native
open scoped Matrix BigOperators
variable {K X J:Type*} [Field K] [Fintype J] [DecidableEq J]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem pair_selector_vanishes_other_group (α:X→ₗ[K](J→K)) (F:X→ₗ[K](Fin 3→K))
    (lam:J→K) (G:Finset J) (g:J→Fin 3→K)
    (hfactor:∀x:X,F x=∑ i∈G,α x i • g i)
    (i j:J) (hi:i∉G) (hj:j∉G) (x:X)
    (hx:α x=Pi.single i (lam i)⁻¹-Pi.single j (lam j)⁻¹):F x=0:=by
  rw [hfactor,hx]
  apply Finset.sum_eq_zero
  intro k hk
  have hki:k≠i:=fun he=>hi (he ▸ hk)
  have hkj:k≠j:=fun he=>hj (he ▸ hk)
  simp [Pi.sub_apply,Pi.single_apply,Ne.symm hki,Ne.symm hkj]

theorem two_disjoint_pair_selectors_independent (α:X→ₗ[K](J→K))
    (lam:J→K) (hlam:∀i,lam i≠0)
    (i j k l:J) (hij:i≠j) (hkl:k≠l) (hik:i≠k) (hil:i≠l)
    (x y:X) (hx:α x=Pi.single i (lam i)⁻¹-Pi.single j (lam j)⁻¹)
    (hy:α y=Pi.single k (lam k)⁻¹-Pi.single l (lam l)⁻¹):
    LinearIndependent K (![x,y]:Fin 2→X):=by
  classical
  have hxi:α x i=(lam i)⁻¹:=by rw [hx];simp [Pi.sub_apply,Pi.single_apply,hij,Ne.symm hij]
  have hyi:α y i=0:=by rw [hy];simp [Pi.sub_apply,Pi.single_apply,hik,hil,Ne.symm hik,Ne.symm hil]
  have hyk:α y k=(lam k)⁻¹:=by rw [hy];simp [Pi.sub_apply,Pi.single_apply,hkl,Ne.symm hkl]
  have hy0:y≠0:=by
    intro he;rw [he,map_zero] at hyk
    exact inv_ne_zero (hlam k) hyk.symm
  apply linearIndependent_fin2.mpr
  refine ⟨hy0,?_⟩
  intro c hc
  have he:=congrFun (congrArg α hc) i
  simp [map_smul,Pi.smul_apply,hxi,hyi] at he
  first | exact hlam i he | exact hlam i he.symm | exact inv_ne_zero (hlam i) he | exact inv_ne_zero (hlam i) he.symm

theorem gale_X_dimension (α:X→ₗ[K](J→K)) (F:X→ₗ[K](Fin 3→K))
    (lam:J→K) (hlam:∀i,lam i≠0) (A B:J→Vec3 K) (base:J)
    (hA:∀i,A i 0≠0) (hB:∀i,B i 0≠0) (c d:J→K)
    (hpair:∀i j:J,∃x:X,α x=Pi.single i (lam i)⁻¹-Pi.single j (lam j)⁻¹)
    (hz:∀x:X,∑ i:J,(α x i)*(lam i)=0)
    (hX:∀x:X,(∑ i:J,α x i • dyad (A i) (B i))=F x 0 • cornerD)
    (hY:∀x:X,(∑ i:J,(α x i*c i) • A i)=F x 1 • (![0,0,1]:Vec3 K))
    (hK:∀x:X,(∑ i:J,(α x i*d i) • B i)=F x 2 • (![0,0,1]:Vec3 K))
    (hXne:∃x:X,F x 0≠0)
    (hDim:Module.finrank K X+1=Fintype.card J)
    (hProj:Module.finrank K X≤Module.finrank K F.range+1):
    Fintype.card J≤3 ∧ (Fintype.card J=3→∃x:X,x≠0∧F x=0):=by
  classical
  obtain ⟨G,hG,hGc,g₁,g₀,h₁,h₀⟩:=
    gale_X_split_factor α F lam hlam A B base hA hB c d hpair hz hX hY hK hXne
  have hr₁:=projected_rank_le_part F α G g₁ h₁
  have hr₀:=projected_rank_le_part F α (Finset.univ\G) g₀ h₀
  have hcard:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G)
  rw [Finset.card_univ] at hcard
  have h4:Fintype.card J≤4:=by omega
  have h3:Fintype.card J≤3:=by
    by_contra hn
    have hc:Fintype.card J=4:=by omega
    have hg₁:G.card=2:=by omega
    have hg₀:(Finset.univ\G).card=2:=by omega
    obtain ⟨i,j,hij,he₁⟩:=Finset.card_eq_two.mp hg₁
    obtain ⟨k,l,hkl,he₀⟩:=Finset.card_eq_two.mp hg₀
    have hi:i∈G:=by rw [he₁];simp
    have hj:j∈G:=by rw [he₁];simp
    have hk:k∈Finset.univ\G:=by rw [he₀];simp
    have hl:l∈Finset.univ\G:=by rw [he₀];simp
    have hiC:i∉Finset.univ\G:=by simp [hi]
    have hjC:j∉Finset.univ\G:=by simp [hj]
    have hkG:k∉G:=(Finset.mem_sdiff.mp hk).2
    have hlG:l∉G:=(Finset.mem_sdiff.mp hl).2
    obtain ⟨x,hx⟩:=hpair i j
    obtain ⟨y,hy⟩:=hpair k l
    have hFx:F x=0:=pair_selector_vanishes_other_group α F lam _ _ h₀ i j hiC hjC x hx
    have hFy:F y=0:=pair_selector_vanishes_other_group α F lam G _ h₁ k l hkG hlG y hy
    have hli:=two_disjoint_pair_selectors_independent α lam hlam i j k l hij hkl
      (fun he=>hkG (he ▸ hi)) (fun he=>hlG (he ▸ hi)) x y hx hy
    have hle:Submodule.span K (Set.range (![x,y]:Fin 2→X))≤F.ker:=by
      apply Submodule.span_le.mpr
      rintro u ⟨p,rfl⟩
      apply LinearMap.mem_ker.mpr
      fin_cases p
      · exact hFx
      · exact hFy
    have hker:=Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli,Fintype.card_fin] at hker
    have hr:=LinearMap.finrank_range_add_finrank_ker F
    omega
  refine ⟨h3,?_⟩
  intro hcard3
  have hr:Module.finrank K F.range≤1:=by omega
  have hker:=LinearMap.finrank_range_add_finrank_ker F
  have hk:F.ker≠⊥:=by
    intro he;rw [he,finrank_bot] at hker
    omega
  obtain ⟨x,hx,hx0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨x,hx0,LinearMap.mem_ker.mp hx⟩

#print axioms pair_selector_vanishes_other_group
#print axioms two_disjoint_pair_selectors_independent
#print axioms gale_X_dimension
end M3TwoTriangle
