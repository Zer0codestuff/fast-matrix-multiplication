import FiniteAvoidanceMDS
import ZeroFreeHankelDichotomy
import ConicFibreExistence
import GenericDyadGroups

/-! Fixed all-low E5 row-conic geometry, all characteristic.
Seven distinct fibres imply all fibres, normal guard excludes full
rowbank and each rowplane meets at most three chosen fibres. MDS
sampling plus the elementary Hankel theorem gives a common linear
row match, retaining the original affine first parameters. -/
open scoped Matrix BigOperators
namespace M3Integration
open Module
variable {K:Type*} [Field K] [IsAlgClosed K]
noncomputable local instance : DecidableEq K := Classical.decEq K

theorem smallIndependentMap_rank (b:K→Fin 3→K) (T:Finset K) (hT:SmallIndependentMap b T)
    (H:Finset {t // t∈T}) : min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>b j.val.val)) := by
  classical
  obtain ⟨G,hG,hcard⟩:=Finset.exists_subset_card_eq (Nat.min_le_right 3 H.card)
  let U:Finset K:=G.map ⟨Subtype.val,Subtype.val_injective⟩
  have hU:U⊆T := by
    intro t ht
    obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp ht
    exact j.property
  have hUc:U.card≤3:=by rw [Finset.card_map,hcard];exact Nat.min_le_left _ _
  have hli:=hT U hU hUc
  let f:{j // j∈G}→{t // t∈U}:=fun j=>⟨j.val.val,Finset.mem_map.mpr ⟨j.val,j.property,rfl⟩⟩
  have hf:Function.Injective f:=fun x y h=>Subtype.ext (Subtype.ext (congrArg (fun z:{t // t∈U}=>z.val) h))
  have hli':LinearIndependent K (fun j:{j // j∈G}=>b j.val.val):=hli.comp f hf
  have hspan:Submodule.span K (Set.range fun j:{j // j∈G}=>b j.val.val)≤
      Submodule.span K (Set.range fun j:{j // j∈H}=>b j.val.val) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨⟨i.val,hG i.property⟩,rfl⟩
  have h:=Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hli',Fintype.card_coe,hcard] at h
  exact h

theorem fixed_conic_row_matching
    (E:Submodule K (MatThree K)) (he:Module.finrank K E=5)
    (F:MatThree K→ₗ[K] Matrix (Fin 2) (Fin 2) K) (hF:normalDetGuard (frobNormalBank E) F)
    (A:(Fin 3→K)≃ₗ[K](Fin 3→K)) (S:Finset K) (hS:7≤S.card)
    (hFib:∀ t∈S,∃ r:Fin 3→K,r≠0 ∧ Matrix.vecMulVec (A (affineQuad t)) r∈E) :
    ∃ B:(Fin 3→K)≃ₗ[K](Fin 3→K),∀ t:K,∀ r:Fin 3→K,
      (Matrix.vecMulVec (A (affineQuad t)) r ∈ E) → r ∈ K ∙ (B (affineQuad t)) := by
  classical
  choose b hb hE using conic_nonzero_row_fibres_of_seven E A S hS hFib
  obtain ⟨T,hT7,hT⟩:=finiteAvoidance_MDS_sample b
    (finiteAvoidance_of_conic_fibres E he F hF A b hb hE) 7
  let J:={t // t∈T}
  let a':J→Fin 3→K:=fun j=>A (affineQuad j.val)
  let b':J→Fin 3→K:=fun j=>b j.val
  have hArank(H:Finset J):min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>a' j.val)) :=
    affineQuad_min_rank A (fun j:J=>j.val) Subtype.val_injective H
  have hBrank(H:Finset J):min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>b' j.val)):=smallIndependentMap_rank b T hT H
  let W:=Submodule.span K (Set.range fun j=>Matrix.vecMulVec (a' j) (b' j))
  have hWE:W≤E:=Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact hE i.val)
  have hJ:Fintype.card J=7:=by rw [Fintype.card_coe,hT7]
  obtain ⟨G,hG,hG5⟩:=Finset.exists_subset_card_eq (show 5≤(Finset.univ:Finset J).card by rw [Finset.card_univ,hJ];decide)
  have hli:=small_subset_dyad_independent a' b' G (by omega) hArank hBrank
  have hle:Submodule.span K (Set.range fun j:{j // j∈G}=>Matrix.vecMulVec (a' j.val) (b' j.val))≤W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i.val,rfl⟩
  have hW5:5≤Module.finrank K W := by
    have h:=Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli,Fintype.card_coe,hG5] at h
    exact h
  have hWEeq:W=E:=Submodule.eq_of_le_of_finrank_le hWE (by rw [he];exact hW5)
  have hDistinct (j k:J)(hjk:j≠k):Matrix.vecMulVec (a' k) (b' k)∉K∙Matrix.vecMulVec (a' j) (b' j) := by
    intro hmem
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hmem
    obtain ⟨d,hd,hda⟩:=dyad_equal_implies_first_proportional (a' k) (a' j) (b' k) (b' j)
      (affineQuad_nonzero A k.val) (hb k.val) c hc.symm
    have h:=congrArg A.symm hda
    have h':affineQuad k.val=d • affineQuad j.val:=by simpa only [map_smul,LinearEquiv.symm_apply_apply,a'] using h
    have h0:=congrFun h' 0
    have hd1:d=1:=by simpa [affineQuad,Pi.smul_apply,smul_eq_mul] using h0.symm
    have h1:=congrFun h' 1
    have heq:k.val=j.val:=by simpa [affineQuad,Pi.smul_apply,smul_eq_mul,hd1] using h1
    exact hjk (Subtype.ext heq.symm)
  obtain ⟨L,R,hLR⟩:=mds_seven_dyad_Hankel a' b'
    (fun j=>affineQuad_nonzero A j.val) (fun j=>hb j.val) hDistinct hArank hBrank
    (by change Module.finrank K W=5;rw [hWEeq,he]) (by omega)
  let B:=A.trans (L.symm.trans R)
  refine ⟨B,?_⟩
  intro t r hr
  by_cases hr0:r=0
  · simp [hr0]
  · have hm:Matrix.vecMulVec (A (affineQuad t)) r∈W:=hWEeq.symm ▸ hr
    obtain ⟨l,m,c,d,hlm,hc,hd,hu,hv⟩:=hLR _ _ (affineQuad_nonzero A t) hr0 hm
    have h1:=congrArg (L.symm.trans R) hu
    have hB:B (affineQuad t)=c • R (binaryQuadratic l m):=by
      simpa [B,map_smul] using h1
    apply Submodule.mem_span_singleton.mpr
    refine ⟨d/c,?_⟩
    rw [hB,smul_smul,div_mul_cancel₀ _ hc,hv]

#print axioms fixed_conic_row_matching
end M3Integration
