import CriticalDyadFactors
/-! From zero-free minimal 3×4 products, distinct dyad groups are MDS3
and MDS4. The proof bootstraps rank-two, rank-three and rank-four
independence using coordinate cuts and Sylvester. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K P R J:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype R] [Fintype J] [DecidableEq J]

theorem dyads_independent_le_five (a:J→P→K) (b:J→R→K)
    (ha3 : ∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)))
    (hb3 : ∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>b j.val)))
    (H:Finset J) (hH:H.card≤5) :
    LinearIndependent K (fun j:{j // j∈H}=>Matrix.vecMulVec (a j.val) (b j.val)) := by
  classical
  apply dyad_independent_of_rank_sum
  intro G hG
  let G' : Finset J := G.map ⟨Subtype.val,Subtype.val_injective⟩
  have hcard : G'.card=G.card := Finset.card_map _
  have hG5 : G.card≤5 := by
    have hh := Finset.card_le_univ G
    rw [Fintype.card_coe] at hh
    omega
  have hsa : Set.range (fun j:{j:{j // j∈H} // j∈G}=>a j.val.val)=
      Set.range (fun j:{j // j∈G'}=>a j.val) := by
    ext x; constructor
    · rintro ⟨j,rfl⟩
      exact ⟨⟨j.val.val,Finset.mem_map.mpr ⟨j.val,j.property,rfl⟩⟩,rfl⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨i,hi,he⟩ := Finset.mem_map.mp j.property
      exact ⟨⟨i,hi⟩,congrArg a he⟩
  have hsb : Set.range (fun j:{j:{j // j∈H} // j∈G}=>b j.val.val)=
      Set.range (fun j:{j // j∈G'}=>b j.val) := by
    ext x; constructor
    · rintro ⟨j,rfl⟩
      exact ⟨⟨j.val.val,Finset.mem_map.mpr ⟨j.val,j.property,rfl⟩⟩,rfl⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨i,hi,he⟩ := Finset.mem_map.mp j.property
      exact ⟨⟨i,hi⟩,congrArg b he⟩
  rw [hsa,hsb]
  have h1 := ha3 G'
  have h2 := hb3 G'
  rw [hcard] at h1 h2
  by_cases hm : G.card≤3
  · rw [Nat.min_eq_right hm] at h1 h2
    omega
  · rw [Nat.min_eq_left (by omega:3≤G.card)] at h1 h2
    omega

theorem all_min_four_rank {X:Type*} [AddCommGroup X] [Module K X] [Module.Finite K X]
    (a:J→X) (ha3:∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)))
    (ha4:∀ H:Finset J,H.card=4→4≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)))
    (H:Finset J) : min 4 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)) := by
  classical
  by_cases h : H.card≤3
  · have hh:=ha3 H
    rw [Nat.min_eq_right h] at hh
    rw [Nat.min_eq_right (by omega:H.card≤4)]
    exact hh
  · obtain ⟨G,hG,hG4⟩:=Finset.exists_subset_card_eq (by omega:4≤H.card)
    have hh:=ha4 G hG4
    have hle : Submodule.span K (Set.range fun j:{j // j∈G}=>a j.val)≤
        Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span ⟨⟨j.val,hG j.property⟩,rfl⟩
    exact le_trans (Nat.min_le_left _ _) (le_trans hh (Submodule.finrank_mono hle))

theorem zeroFree_critical_three_four_MDS (a:J→P→K) (b:J→R→K)
    (hp:Fintype.card P=3) (hr:Fintype.card R=4)
    (he:Module.finrank K (dyadCode a b)=6)
    (ha:∀ j,a j≠0) (hb:∀ j,b j≠0)
    (hDistinct:∀ j k,j≠k→Matrix.vecMulVec (a k) (b k)∉K∙Matrix.vecMulVec (a j) (b j))
    (hz:∀ x:P→K,∀ y:R→K,x≠0→y≠0→evalBank a x*evalBank b y≠0) :
    (∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val))) ∧
    (∀ H:Finset J,min 4 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>b j.val))) := by
  classical
  have hrev (j k:J) (hjk:j≠k) :
      Matrix.vecMulVec (b k) (a k)∉K∙Matrix.vecMulVec (b j) (a j) := by
    intro hh
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hh
    apply hDistinct j k hjk
    refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
    have h := congrArg Matrix.transpose hc
    ext p r
    have h' := congrFun (congrFun h p) r
    simpa [Matrix.transpose_apply,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using h'
  have he' : Module.finrank K (dyadCode b a)=6 := by rw [dyadCode_comm b a,he]
  have hz' (y:R→K) (x:P→K) (hy:y≠0) (hx:x≠0) :
      evalBank b y*evalBank a x≠0 := by rw [mul_comm];exact hz x y hx hy
  have hpairA (j k:J) (hjk:j≠k):LinearIndependent K (![a j,a k]:Fin 2→P→K) :=
    critical_pair_factor_independent a b (by omega) (by omega) (by omega) hz ha hb hDistinct j k hjk
  have hpairB (j k:J) (hjk:j≠k):LinearIndependent K (![b j,b k]:Fin 2→R→K) :=
    critical_pair_factor_independent b a (by omega) (by omega) (by omega) hz' hb ha hrev j k hjk
  have ha3 : ∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)) := by
    apply all_min_three_rank a ha hpairA
    intro H hH
    have he := critical_dyads_factor_rank a b (by omega) (by omega) (by omega) hz H (by omega)
      (triple_dyads_independent a b ha hb hpairA hpairB H (by omega))
    rwa [hH] at he
  have hb3 : ∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>b j.val)) := by
    apply all_min_three_rank b hb hpairB
    intro H hH
    have he := critical_dyads_factor_rank b a (by omega) (by omega) (by omega) hz' H (by omega)
      (triple_dyads_independent b a hb ha hpairB hpairA H (by omega))
    rwa [hH] at he
  refine ⟨ha3,all_min_four_rank b hb3 ?_⟩
  intro H hH
  have he := critical_dyads_factor_rank b a (by omega) (by omega) (by omega) hz' H (by omega)
    (dyads_independent_le_five b a hb3 ha3 H (by omega))
  rwa [hH] at he

#print axioms dyads_independent_le_five
#print axioms zeroFree_critical_three_four_MDS
end M3Integration
