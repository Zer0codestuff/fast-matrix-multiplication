import FrobNormalDimension
import AffineQuadMDS

/-! Exact physical normal-space reduction of a one-dimensional
projected split-column defect, including the impossible maximal
three-dimensional row-defect quotient. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K:Type*} [Field K] [IsAlgClosed K]

def defectDyadSpace
    (E:Submodule K (MatThree K)) (a0:Fin 3→K) (V0:MatThree K) :
    Submodule K (MatThree K) :=
  E⊔Submodule.span K (Set.range fun q:Fin 3=>Matrix.vecMulVec a0 (fun s=>V0 q s))

theorem defectDyadSpace_dim_bounds
    (E:Submodule K (MatThree K)) (he:Module.finrank K E=5)
    (a0:Fin 3→K) (V0:MatThree K)
    (hbad:∃ q,Matrix.vecMulVec a0 (fun s=>V0 q s)∉E) :
    6≤Module.finrank K (defectDyadSpace E a0 V0)∧
      Module.finrank K (defectDyadSpace E a0 V0)≤8 := by
  let R:=Submodule.span K (Set.range fun q:Fin 3=>Matrix.vecMulVec a0 (fun s=>V0 q s))
  have hr:=finrank_range_le_card (R:=K) (fun q:Fin 3=>Matrix.vecMulVec a0 (fun s=>V0 q s))
  rw [Fintype.card_fin] at hr
  change Module.finrank K R≤3 at hr
  have hsup:=Submodule.finrank_sup_add_finrank_inf_eq E R
  change Module.finrank K ↥(E⊔R)+Module.finrank K ↥(E⊓R)=Module.finrank K E+Module.finrank K R at hsup
  rw [he] at hsup
  have hlt:E<E⊔R := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro h
    obtain ⟨q,hq⟩:=hbad
    exact hq (h.symm ▸ (show R≤E⊔R from le_sup_right) (Submodule.subset_span ⟨q,rfl⟩))
  have hh:=Submodule.finrank_lt_finrank_of_lt hlt
  rw [he] at hh
  change 6≤Module.finrank K ↥(E⊔R)∧Module.finrank K ↥(E⊔R)≤8
  omega

theorem frob_outer_zero_of_normalEval_zero
    (N:MatThree K) (a s:Fin 3→K) (h:N.transpose.mulVec a=0) :
    frobToDual N (Matrix.vecMulVec a s)=0 := by
  rw [frobToDual_apply]
  have he:∑ i:Fin 3,∑ j:Fin 3,N i j*Matrix.vecMulVec a s i j=
      dotProduct (N.transpose.mulVec a) s := by
    simp only [Matrix.vecMulVec_apply,dotProduct,Matrix.mulVec,Matrix.transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he,h,zero_dotProduct]

theorem defectProjecting_normal_exists
    (E:Submodule K (MatThree K)) (he:Module.finrank K E=5)
    (a0 a:Fin 3→K) (V0 V:MatThree K) (k:K) (hk:k≠0)
    (hProj:∀ q:Fin 3,Matrix.vecMulVec a (fun s=>V q s)-
      k • Matrix.vecMulVec a0 (fun s=>V0 q s)∈E) :
    ∃ N:MatThree K,N∈frobNormalBank (defectDyadSpace E a0 V0)∧N≠0∧N.transpose.mulVec a=0 := by
  let L:=frobNormalBank E
  let R:=Submodule.span K (Set.range fun q:Fin 3=>Matrix.vecMulVec a0 (fun s=>V0 q s))
  let f:L→ₗ[K](Fin 3→K):=(rightApply a).comp ((Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap.comp L.subtype)
  have hL:Module.finrank K L=4 := by
    have h:=frobNormalBank_finrank_add E
    change Module.finrank K L+Module.finrank K E=9 at h
    omega
  have hdim:=f.finrank_range_add_finrank_ker
  have hR:=Submodule.finrank_le f.range
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hR
  have hker:f.ker≠⊥:=by intro he;rw [he,finrank_bot,hL] at hdim;omega
  obtain ⟨N,hN,hN0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hNa:N.val.transpose.mulVec a=0:=hN
  have hNL:N.val∈frobNormalBank E:=N.property
  have hnR:R≤(frobToDual N.val).ker := by
    apply Submodule.span_le.mpr
    rintro z ⟨q,rfl⟩
    have hh:= (mem_frobNormalBank_iff E N.val).mp hNL _ (hProj q)
    rw [map_sub,map_smul,frob_outer_zero_of_normalEval_zero N.val a _ hNa,zero_sub,neg_eq_zero,smul_eq_zero] at hh
    exact LinearMap.mem_ker.mpr (hh.resolve_left hk)
  have hnE:E≤(frobToDual N.val).ker:=fun C hC=>LinearMap.mem_ker.mpr ((mem_frobNormalBank_iff E N.val).mp hNL C hC)
  have hn:=sup_le hnE hnR
  exact ⟨N.val,(mem_frobNormalBank_iff _ _).mpr (fun C hC=>LinearMap.mem_ker.mp (hn hC)),
    fun h=>hN0 (Subtype.ext h),hNa⟩

theorem maximal_rowDefect_quotient_impossible
    (E:Submodule K (MatThree K)) (he:Module.finrank K E=5)
    (a0:Fin 3→K) (V0:MatThree K)
    (hD:Module.finrank K (defectDyadSpace E a0 V0)=8)
    (t:Fin 3→K) (ht:Function.Injective t)
    (V:Fin 3→MatThree K) (k:Fin 3→K) (hk:∀ j,k j≠0)
    (hProj:∀ j q:Fin 3,Matrix.vecMulVec (affineQuad (t j)) (fun s=>V j q s)-
      k j • Matrix.vecMulVec a0 (fun s=>V0 q s)∈E) : False := by
  let L:=frobNormalBank (defectDyadSpace E a0 V0)
  have hL:Module.finrank K L=1:=by
    have hh:=frobNormalBank_finrank_add (defectDyadSpace E a0 V0)
    change Module.finrank K L+Module.finrank K (defectDyadSpace E a0 V0)=9 at hh
    rw [hD] at hh
    change Module.finrank K L=1
    omega
  choose N hN hN0 hNa using fun j=>defectProjecting_normal_exists E he a0 (affineQuad (t j)) V0 (V j) (k j) (hk j) (hProj j)
  have hspan:L=K∙N 0:=by
    symm
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (hN 0))
    rw [finrank_span_singleton (hN0 0),hL]
  have h0(j:Fin 3):(N 0).transpose.mulVec (affineQuad (t j))=0 := by
    have hm:=hN j
    change N j∈L at hm
    rw [hspan] at hm
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
    have hc0:c≠0:=by intro he;rw [he,zero_smul] at hc;exact hN0 j hc.symm
    have hh:=hNa j
    rw [←hc,Matrix.transpose_smul,Matrix.smul_mulVec] at hh
    exact (smul_eq_zero.mp hh).resolve_left hc0
  have hLI:LinearIndependent K (fun j=>affineQuad (t j)):=by
    simpa only [LinearEquiv.refl_apply] using affineQuad_small_independent (LinearEquiv.refl K _) t ht (by decide)
  have htop:Submodule.span K (Set.range fun j=>affineQuad (t j))=⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,finrank_span_eq_card hLI,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hle:Submodule.span K (Set.range fun j=>affineQuad (t j))≤(N 0).transpose.mulVecLin.ker :=
    Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact h0 j)
  rw [htop] at hle
  have hzero:(N 0).transpose.mulVecLin=0 := by
    apply LinearMap.ker_eq_top.mp
    exact top_le_iff.mp hle
  have hh:(N 0).transpose=0:=Matrix.mulVecLin_injective (by simpa using hzero)
  exact hN0 0 (by rw [←Matrix.transpose_transpose (N 0),hh,Matrix.transpose_zero])

set_option pp.fullNames true
#print axioms defectDyadSpace_dim_bounds
#print axioms defectProjecting_normal_exists
#print axioms maximal_rowDefect_quotient_impossible
end M3Integration
