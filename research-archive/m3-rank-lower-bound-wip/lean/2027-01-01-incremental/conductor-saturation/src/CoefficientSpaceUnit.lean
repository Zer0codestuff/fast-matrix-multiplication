import CoefficientPairBridge
import RankOneNetCompression
import BinaryRankOneNormalGauge
/-! In a zero-free binary evaluation family with native block rank
at least five, its coefficient matrix span contains an invertible
member. Otherwise the rank-one space has a common row kernel or
a common image line, both incompatible with the native hypotheses. -/
open scoped BigOperators Matrix Kronecker
namespace M3Foundation
open Module
variable {K J:Type*} [Field K] [Fintype J]

def coefficientSpace (E:J→BinMat K) : Submodule K (BinMat K):=
  Submodule.span K (Set.range E)

theorem coefficient_output_column (E:J→BinMat K) (P:J→PhysicalMat K)
    (x:((Fin 2×Fin 3)→K)) (s:Fin 3) :
    (fun i=>(coefficientFlatten E P).mulVec x (i,s))=
      ∑ j,(E j).mulVec (fun b=>(P j).mulVec (fun p=>x (b,p)) s) := by
  funext i
  have he (k:Fin 2×Fin 3):coefficientFlatten E P (i,s) k=∑ j,E j i k.1*P j s k.2:=by
    simp [coefficientFlatten,Matrix.sum_apply,Matrix.kroneckerMap_apply]
  change (∑ k:Fin 2×Fin 3,coefficientFlatten E P (i,s) k*x k)=_
  simp_rw [he,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Fintype.sum_prod_type]
  change (∑ b:Fin 2,∑ p:Fin 3,(E j i b*P j s p)*x (b,p))=
    ∑ b:Fin 2,E j i b*(∑ p:Fin 3,P j s p*x (b,p))
  simp_rw [Finset.mul_sum,mul_assoc]

theorem coefficient_pure_output (E:J→BinMat K) (P:J→PhysicalMat K)
    (z:Fin 2→K) (u:Fin 3→K) (s:Fin 3) :
    (fun i=>(coefficientFlatten E P).mulVec (pureCoefficientInput z u) (i,s))=
      ∑ j,((P j).mulVec u s)•(E j).mulVec z := by
  rw [coefficient_output_column]
  apply Finset.sum_congr rfl
  intro j hj
  have he:(fun b=>(P j).mulVec (fun p=>pureCoefficientInput z u (b,p)) s)=
      ((P j).mulVec u s)•z:=by
    funext b
    change (P j).mulVec (z b•u) s=(P j).mulVec u s*z b
    rw [Matrix.mulVec_smul]
    simp [Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he,Matrix.mulVec_smul]

theorem coefficient_common_kernel_impossible (E:J→BinMat K) (P:J→PhysicalMat K)
    (hz:CoefficientZeroFree E P) (z:Fin 2→K) (hz0:z≠0)
    (hker:∀ j,(E j).mulVec z=0) : False := by
  let u:Fin 3→K:=Pi.single 0 1
  have hu:u≠0:=by simp [u]
  apply hz z u hz0 hu
  funext k
  obtain ⟨i,s⟩:=k
  have hh:=congrFun (coefficient_pure_output E P z u s) i
  simp [hker] at hh
  exact hh

theorem coefficient_common_image_bound (E:J→BinMat K) (P:J→PhysicalMat K)
    (H:Submodule K (Fin 2→K)) (hH:Module.finrank K H≤1)
    (himg:∀ j,(E j).mulVecLin.range≤H) :
    (coefficientFlatten E P).rank≤3 := by
  let f:(Fin 3→H)→ₗ[K]((Fin 2×Fin 3)→K):={
    toFun x i:=(x i.2).val i.1
    map_add' x y:=rfl
    map_smul' c x:=rfl }
  have hle:(coefficientFlatten E P).mulVecLin.range≤f.range:=by
    rintro y ⟨x,rfl⟩
    have hh (s:Fin 3):(fun i=>(coefficientFlatten E P).mulVec x (i,s))∈H:=by
      rw [coefficient_output_column]
      exact H.sum_mem (fun j hj=>himg j ⟨fun b=>(P j).mulVec (fun p=>x (b,p)) s,rfl⟩)
    exact ⟨fun s=>⟨_,hh s⟩,rfl⟩
  have hd:Module.finrank K ((coefficientFlatten E P).mulVecLin.range)≤Module.finrank K (Fin 3→H):=
    (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le f)
  letI : ∀ i:Fin 3,Module.Free K H:=fun _=>Module.Free.of_divisionRing K H
  rw [Module.finrank_pi_fintype (R:=K) (ι:=Fin 3) (M:=fun _=>H),Matrix.finrank_range_mulVecLin] at hd
  simp at hd
  omega

def binaryMulVecMap : BinMat K→ₗ[K]((Fin 2→K)→ₗ[K](Fin 2→K)) where
  toFun A:=A.mulVecLin
  map_add' A B:=by apply LinearMap.ext;intro x;exact Matrix.add_mulVec A B x
  map_smul' a A:=by apply LinearMap.ext;intro x;exact Matrix.smul_mulVec a A x

theorem binary_det_zero_rank_le_one (A:BinMat K) (hdet:A.det=0) : A.rank≤1 := by
  have he:A 0 0*A 1 1-A 0 1*A 1 0=0:=by simpa [Matrix.det_fin_two] using hdet
  have hker:∃ x:Fin 2→K,x≠0∧A.mulVec x=0:=by
    by_cases h0:A 0 0≠0∨A 0 1≠0
    · let x:Fin 2→K:=![-A 0 1,A 0 0]
      have hx:x≠0:=by
        intro hz
        have h0':A 0 0=0:=by simpa [x] using congrFun hz 1
        have h1':A 0 1=0:=by simpa [x] using congrFun hz 0
        exact h0.elim (fun h=>h h0') (fun h=>h h1')
      refine ⟨x,hx,?_⟩
      funext i
      fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,x] <;> first | (ring; done) | (linear_combination he; done) | linear_combination -he
    · push_neg at h0
      by_cases h1:A 1 0≠0∨A 1 1≠0
      · let x:Fin 2→K:=![-A 1 1,A 1 0]
        have hx:x≠0:=by
          intro hz
          have h0':A 1 0=0:=by simpa [x] using congrFun hz 1
          have h1':A 1 1=0:=by simpa [x] using congrFun hz 0
          exact h1.elim (fun h=>h h0') (fun h=>h h1')
        refine ⟨x,hx,?_⟩
        funext i
        fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,x,h0.1,h0.2] <;> ring
      · push_neg at h1
        refine ⟨Pi.single 0 1,by simp,?_⟩
        rw [Matrix.mulVec_single_one]
        funext i
        fin_cases i <;> simp [h0.1,h1.1]
  obtain ⟨x,hx,hx0⟩:=hker
  have hpos:0<Module.finrank K A.mulVecLin.ker:=by
    have hh:=Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem x _).mpr (show x∈A.mulVecLin.ker from hx0))
    rw [finrank_span_singleton hx] at hh
    omega
  have hd:=LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  omega

theorem coefficientSpace_has_unit [IsAlgClosed K] (E:J→BinMat K) (P:J→PhysicalMat K)
    (hz:CoefficientZeroFree E P) (hq:5≤(coefficientFlatten E P).rank) :
    ∃ T∈coefficientSpace E,T.det≠0 := by
  classical
  by_contra! hbad
  let L:=coefficientSpace E
  let N:=L.map binaryMulVecMap
  have hr:∀ T∈N,Module.finrank K T.range≤1:=by
    rintro T ⟨A,hA,rfl⟩
    rw [show Module.finrank K (binaryMulVecMap A).range=A.rank from Matrix.finrank_range_mulVecLin _]
    exact binary_det_zero_rank_le_one A (hbad A hA)
  have hk:∀ z:Fin 2→K,z≠0→∃ T∈N,T z≠0:=by
    intro z hz0
    by_contra! he
    apply coefficient_common_kernel_impossible E P hz z hz0
    intro j
    exact he (binaryMulVecMap (E j)) ⟨_,Submodule.subset_span ⟨j,rfl⟩,rfl⟩
  obtain ⟨H,hH,himg⟩:=rankOne_net_common_image N (by simp [Module.finrank_fintype_fun_eq_card]) hr hk
  have hcap:=coefficient_common_image_bound E P H (by omega)
    (fun j=>himg (binaryMulVecMap (E j)) ⟨_,Submodule.subset_span ⟨j,rfl⟩,rfl⟩)
  omega

theorem coefficient_small_span_transpose_rank [IsAlgClosed K]
    (E:J→BinMat K) (P:J→PhysicalMat K)
    (hL:Module.finrank K (coefficientSpace E)≤3)
    (hz:CoefficientZeroFree E P) (hq:5≤(coefficientFlatten E P).rank) :
    (coefficientFlatten E P).rank=(coefficientFlatten (fun j=>(E j).transpose) P).rank := by
  let L:=coefficientSpace E
  change Module.finrank K L≤3 at hL
  by_cases h2:Module.finrank K L≤2
  · obtain ⟨T,hT,hdet⟩:=coefficientSpace_has_unit E P hz hq
    obtain ⟨G,hG,hform⟩:=binary_small_space_unit_symmetric L h2 T hT hdet
    apply coefficientFlatten_symmetrizable_rank E P G 1 hG (by simp)
    intro j
    rw [Matrix.mul_one]
    exact hform _ (Submodule.subset_span ⟨j,rfl⟩)
  · have hL3:Module.finrank K L=3:=by omega
    have hd:=finrank_traceAnnihilator L
    change Module.finrank K L+Module.finrank K (traceAnnihilator L)=2*2 at hd
    have hn0:traceAnnihilator L≠⊥:=by intro he;rw [he,finrank_bot] at hd;omega
    obtain ⟨N,hN,hN0⟩:=(Submodule.ne_bot_iff _).mp hn0
    by_cases hdet:N.det≠0
    · obtain ⟨G,hG,hform⟩:=binary_trace_normal_unit_symmetric L N hN hdet
      apply coefficientFlatten_symmetrizable_rank E P G 1 hG (by simp)
      intro j
      rw [Matrix.mul_one]
      exact hform _ (Submodule.subset_span ⟨j,rfl⟩)
    · have hN1:N.rank≤1:=binary_det_zero_rank_le_one N (by simpa using hdet)
      obtain ⟨G,H,hG,hH,hcorner⟩:=binary_rankone_normal_missing_corner L N hN hN0 hN1
      let F:J→BinMat K:=fun j=>G*E j*H
      have hFcorner (j:J):F j 1 1=0:=hcorner _ (Submodule.subset_span ⟨j,rfl⟩)
      have hFzero:=coefficientGauge_zeroFree E P G H hG hH hz
      have he:=coefficientMissingCorner_rank F P hFcorner hFzero
      rw [←coefficientFlatten_gauge_rank E P G H hG hH,
        ←coefficientTranspose_gauge_rank E P G H hG hH]
      exact he

#print axioms coefficientSpace_has_unit
#print axioms coefficient_small_span_transpose_rank
end M3Foundation
