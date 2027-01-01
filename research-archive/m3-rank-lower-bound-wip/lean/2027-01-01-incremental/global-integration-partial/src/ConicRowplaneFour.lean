import NoFullConicRowbank
import AffineQuadMDS

/-! Four distinct affine conic first directions cannot have
nonzero rank-one row fibres all within one fixed rowplane.
This replaces the curve-degree/separability argument entirely. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem rankone_conic_four_outside_rowplane
    (E:Submodule K (MatThree K)) (he:Module.finrank K E=5)
    (F:MatThree K→ₗ[K] Matrix (Fin 2) (Fin 2) K) (hF:normalDetGuard (frobNormalBank E) F)
    (A:(Fin 3→K)≃ₗ[K](Fin 3→K)) (t:Fin 4→K) (ht:Function.Injective t)
    (b:Fin 4→Fin 3→K) (hb:∀ i,b i≠0)
    (hE:∀ i,Matrix.vecMulVec (A (affineQuad (t i))) (b i)∈E)
    (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H≤2) (hB:∀ i,b i∈H) : False := by
  classical
  let a:=fun i:Fin 4=>A (affineQuad (t i))
  let L:=Submodule.span K (Set.range b)
  have hspanA:Submodule.span K (Set.range a)=⊤ := by
    have h:=affineQuad_min_rank A t ht (Finset.univ:Finset (Fin 4))
    have he':Set.range (fun j:{j // j∈(Finset.univ:Finset (Fin 4))}=>a j.val)=Set.range a := by
      ext v
      constructor
      · rintro ⟨i,rfl⟩;exact ⟨i.val,rfl⟩
      · rintro ⟨i,rfl⟩;exact ⟨⟨i,Finset.mem_univ _⟩,rfl⟩
    change min 3 (Finset.univ:Finset (Fin 4)).card≤Module.finrank K (Submodule.span K (Set.range fun j:{j // j∈(Finset.univ:Finset (Fin 4))}=>a j.val)) at h
    rw [he',Finset.card_univ,Fintype.card_fin] at h
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    exact h
  by_cases hL:Module.finrank K L≤1
  · let r:=b 0
    have hr:r≠0:=hb 0
    have hspan:K∙r=L := by
      apply Submodule.eq_of_le_of_finrank_le
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨0,rfl⟩)
      · rw [finrank_span_singleton hr]
        exact hL
    have hrow(i:Fin 4):Matrix.vecMulVec (a i) r∈E := by
      have hmem:b i∈K∙r:=hspan.symm ▸ (Submodule.subset_span ⟨i,rfl⟩:b i∈L)
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hmem
      have hc0:c≠0:=fun he=>hb i (by rw [←hc,he,zero_smul])
      have hn:=E.smul_mem c⁻¹ (hE i)
      have he': Matrix.vecMulVec (a i) (b i)=c • Matrix.vecMulVec (a i) r := by
        rw [←hc]
        ext p q
        simp [Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc]
      rw [he',smul_smul,inv_mul_cancel₀ hc0,one_smul] at hn
      exact hn
    have hfull:∀ p:Fin 3→K,Matrix.vecMulVec p r∈E := by
      have hle:Submodule.span K (Set.range a)≤E.comap (commonRightLin r) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact hrow i
      rw [hspanA] at hle
      intro p
      exact hle Submodule.mem_top
    exact normalGuard_no_full_rowbank E he F hF r hr hfull
  · have hli:LinearIndependent K (fun i=>Matrix.vecMulVec (a i) (b i)) := by
      apply dyad_independent_of_rank_sum
      intro G hG
      have hA:=affineQuad_min_rank A t ht G
      change min 3 G.card≤Module.finrank K (Submodule.span K (Set.range fun j:{j // j∈G}=>a j.val)) at hA
      obtain ⟨i,hi⟩:=Finset.card_pos.mp hG
      have hB1:1≤Module.finrank K (Submodule.span K (Set.range fun j:{j // j∈G}=>b j.val)) := by
        have hl:K∙b i≤Submodule.span K (Set.range fun j:{j // j∈G}=>b j.val):=
          (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
        have q:=Submodule.finrank_mono hl
        rwa [finrank_span_singleton (hb i)] at q
      by_cases hg3:G.card≤3
      · rw [Nat.min_eq_right hg3] at hA
        omega
      · have hg4:G.card=4 := by
          have hh:=Finset.card_le_univ G
          rw [Fintype.card_fin] at hh
          omega
        have hg:G=Finset.univ:=Finset.eq_univ_of_card G (by rw [hg4,Fintype.card_fin])
        have he':Set.range (fun j:{j // j∈G}=>b j.val)=Set.range b := by
          ext v
          constructor
          · rintro ⟨j,rfl⟩;exact ⟨j.val,rfl⟩
          · rintro ⟨j,rfl⟩;exact ⟨⟨j,by simp [hg]⟩,rfl⟩
        rw [he']
        change G.card < Module.finrank K (Submodule.span K (Set.range fun j:{j // j∈G}=>a j.val))+Module.finrank K L
        change ¬Module.finrank K L≤1 at hL
        rw [Nat.min_eq_left (by omega:3≤G.card)] at hA
        omega
    have hAnn:=laneAnnihilator_finrank H
    rw [Fintype.card_fin] at hAnn
    have hN:laneAnnihilator H≠⊥ := by
      intro h;rw [h,finrank_bot] at hAnn;omega
    obtain ⟨x,hxH,hx⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hN
    have hleft:Submodule.span K (Set.range fun i=>Matrix.vecMulVec (a i) (b i))≤E⊓(rightApply x).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      refine ⟨hE i,?_⟩
      have hz:dotProduct x (b i)=0:=(Submodule.mem_dualAnnihilator (dotLin x)).mp hxH _ (hB i)
      change (Matrix.vecMulVec (a i) (b i)).mulVec x=0
      rw [Matrix.vecMulVec_mulVec,dotProduct_comm,hz]
      simp
    have hh:=Submodule.finrank_mono hleft
    rw [finrank_span_eq_card hli,Fintype.card_fin] at hh
    have hcap:=normalGuard_rightKernel_le_three E he F hF x hx
    exact (by decide:¬4≤3) (hh.trans hcap)

#print axioms rankone_conic_four_outside_rowplane
end M3Integration
