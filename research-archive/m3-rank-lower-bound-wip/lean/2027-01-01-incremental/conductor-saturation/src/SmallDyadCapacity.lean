import SmallDyadStructure
/-! Capacity consequence: rank-one dyad span≤3, physical left point
capacity3/plane8 and projective right point capacity8 imply total≤11.
This replaces the conic/isolated rank-one locus classification in the
second-conductor t3 q6 rank-five-response argument. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation Module
variable {K I R : Type*} [Field K] [Fintype I] [Fintype R]

theorem singleton_span_eq_of_nonzero_mem {X : Type*} [AddCommGroup X] [Module K X]
    (x y:X) (hx:x≠0) (hy:y≠0) (h:x∈K∙y) : K∙x=K∙y := by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
  have hc0:c≠0 := by intro hz; exact hx (by rw [hz,zero_smul] at hc;exact hc.symm)
  apply le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  refine Submodule.mem_span_singleton.mpr ⟨c⁻¹,?_⟩
  rw [←hc,smul_smul,inv_mul_cancel₀ hc0,one_smul]

theorem small_dyad_bank_capacity (a:I→Fin 3→K) (b:I→R→K)
    (ha:∀ i,a i≠0) (hb:∀ i,b i≠0)
    (hspan:Module.finrank K (Submodule.span K (Set.range fun i=>Matrix.vecMulVec (a i) (b i)))≤3)
    (hpoint:∀ (L:Submodule K (Fin 3→K)),Module.finrank K L≤1→∀ G:Finset I,
      (∀ i∈G,a i∈L)→G.card≤3)
    (hplane:∀ (L:Submodule K (Fin 3→K)),Module.finrank K L≤2→∀ G:Finset I,
      (∀ i∈G,a i∈L)→G.card≤8)
    (hright:∀ (L:Submodule K (R→K)),Module.finrank K L≤1→∀ G:Finset I,
      (∀ i∈G,b i∈L)→G.card≤8) : Fintype.card I≤11 := by
  classical
  let A:=Submodule.span K (Set.range a)
  by_cases hA:Module.finrank K A≤2
  · have hh:=hplane A hA Finset.univ (fun i _=>Submodule.subset_span ⟨i,rfl⟩)
    rw [Finset.card_univ] at hh;omega
  have hAtop:A=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    have hbnd:=Submodule.finrank_le A
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hbnd
    omega
  obtain ⟨j,e,hE,hstruct⟩:=small_dyad_bank_structure a b hb hAtop hspan
  let f:I→Submodule K (R→K):=fun i=>K∙b i
  let g:Fin 3→Submodule K (R→K):=fun k=>K∙b (j k)
  let C:=Finset.univ.image g
  let B:=fun L:Submodule K (R→K)=>Finset.univ.filter (fun k:Fin 3=>g k=L)
  let H:=fun L:Submodule K (R→K)=>Finset.univ.filter (fun i:I=>f i=L)
  have heq (i:I) (k:Fin 3) (hk:e.repr (a i) k≠0):f i=g k :=
    singleton_span_eq_of_nonzero_mem _ _ (hb i) (hb (j k)) (hstruct i k hk)
  have hMaps (i:I) : f i∈C := by
    have hk:∃ k,e.repr (a i) k≠0 := by
      by_contra! hz
      exact ha i (e.repr.injective (by ext k;simp [hz k]))
    obtain ⟨k,hk⟩:=hk
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,(heq i k hk).symm⟩
  have hBn (L:Submodule K (R→K)) (hL:L∈C) : 1≤(B L).card := by
    obtain ⟨k,hk,hkL⟩:=Finset.mem_image.mp hL
    exact Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨hk,hkL⟩⟩
  have hsumB : ∑ L∈C,(B L).card=3 := by
    symm;simpa [C,B] using Finset.card_eq_sum_card_image g Finset.univ
  have hsumH : ∑ L∈C,(H L).card=Fintype.card I := by
    symm
    simpa [H] using (Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=C) (f:=f) (fun i _=>hMaps i))
  by_cases hc:C.card≤1
  · let L:=g 0
    have hL:L∈C := Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
    have hLa (i:I):f i=L := by
      by_contra hn
      have hh:=Finset.card_le_card (show {f i,L}⊆C from Finset.insert_subset_iff.mpr ⟨hMaps i,Finset.singleton_subset_iff.mpr hL⟩)
      simp [hn] at hh
      omega
    have hL1:Module.finrank K L=1 := finrank_span_singleton (hb (j 0))
    have hh:=hright L hL1.le Finset.univ (fun i _=>hLa i ▸ Submodule.mem_span_singleton_self (b i))
    rw [Finset.card_univ] at hh;omega
  have hcount (L:Submodule K (R→K)) (hL:L∈C) : (H L).card+2≤5*(B L).card := by
    have hBpos:=hBn L hL
    have hBmax:(B L).card≤2 := by
      by_contra! hn
      have hh : (B L).card≤3 := by simpa using Finset.card_le_univ (B L)
      have hBfull : B L=Finset.univ := Finset.eq_univ_of_card (B L) (by simpa using (show (B L).card=3 by omega))
      have hCsingle:C⊆{L} := by
        intro L' hL'
        obtain ⟨k,_,hk⟩:=Finset.mem_image.mp hL'
        have hmem:k∈B L:=by rw [hBfull];exact Finset.mem_univ _
        exact Finset.mem_singleton.mpr (hk.symm.trans (Finset.mem_filter.mp hmem).2)
      have hsmall:=Finset.card_le_card hCsingle
      simp at hsmall
      omega
    let E:=Submodule.span K (Set.range fun k:{k // k∈B L}=>e k.val)
    have hdim:Module.finrank K E≤(B L).card := by
      have hh:=finrank_range_le_card (R:=K) (fun k:{k // k∈B L}=>e k.val)
      rw [Fintype.card_coe] at hh
      exact hh
    have hIn (i:I) (hi:i∈H L):a i∈E := by
      rw [← e.sum_repr (a i)]
      apply Submodule.sum_mem
      intro k hk
      by_cases hz:e.repr (a i) k=0
      · rw [hz,zero_smul];exact E.zero_mem
      · have hkL:g k=L := (heq i k hz).symm.trans (Finset.mem_filter.mp hi).2
        exact E.smul_mem _ (Submodule.subset_span ⟨⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hkL⟩⟩,rfl⟩)
    by_cases hB1:(B L).card=1
    · have hsmall:=hpoint E (by omega) (H L) hIn
      omega
    · have hsmall:=hplane E (by omega) (H L) hIn
      omega
  have hh:=Finset.sum_le_sum (s:=C) hcount
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,← Finset.mul_sum,hsumB,hsumH] at hh
  omega

#print axioms small_dyad_bank_capacity
end M3Integration
