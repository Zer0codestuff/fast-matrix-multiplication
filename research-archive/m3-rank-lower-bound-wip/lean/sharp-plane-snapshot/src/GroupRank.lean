import RowLane

/-! Exact Sylvester bound for a fixed physical B row, and the full
physical section criterion. -/
open scoped BigOperators Matrix
namespace M3SharpPlane
open M3Foundation M3Conductor M3Native
variable {K P Q S I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

theorem beta_outerRightLin_dot (T:MatrixTape K P Q S I)
    (s:S→K) (h:Q→K) (i:I) :
    T.beta (outerRightLin h s) i=dotProduct h ((T.V i).mulVec s) := by
  change (∑ j,∑ q,s j*h q*T.V i q j)=_
  rw [Finset.sum_comm]
  simp only [dotProduct,Matrix.mulVec]
  simp_rw [Finset.mul_sum]
  congr 1
  funext q
  congr 1
  funext j
  ring

theorem physicalFibre_full_rowbank
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (H:Submodule K (P→K)) (G:Finset I) (hG:planeGroup T H G)
    (k:P→K) (hk:k∈laneAnnihilator H) (hk0:k≠0)
    (eta0:Q→K) (u t:Outside G→K)
    (hu:∀ j,u j=exteriorMaskLin T G k j eta0)
    (hu0:∀ j,u j≠0)
    (hsep:∀ i j,t i=t j→(u i)⁻¹ • exteriorMaskLin T G k i=
      (u j)⁻¹ • exteriorMaskLin T G k j)
    (j0:Outside G) (hn:Fintype.card S≤Module.finrank K (physicalFibre T G t (t j0))) :
    ∃ p:Q→K,p≠0 ∧ physicalFibre T G t (t j0)=(outerRightLin (K:=K) (P:=S) p).range := by
  let p := fun q=>(u j0)⁻¹*dotProduct k (fun p=>T.U j0.val p q)
  have hp:p≠0 := by
    intro he
    have hh : dotProduct p eta0=1 := by
      change dotProduct (fun q=>(u j0)⁻¹*dotProduct k (fun p=>T.U j0.val p q)) eta0=1
      simp_rw [dotProduct,mul_assoc,←Finset.mul_sum]
      change (u j0)⁻¹*exteriorMaskLin T G k j0 eta0=1
      rw [←hu,inv_mul_cancel₀ (hu0 j0)]
    rw [he,zero_dotProduct] at hh
    exact zero_ne_one hh
  refine ⟨p,hp,?_⟩
  apply Submodule.eq_of_le_of_finrank_le
  · intro B hB
    exact ⟨B.mulVec eta0,(exterior_fibre_section_shape hT H G hG k hk hk0 eta0 u t hu hu0 hsep j0 B hB).symm⟩
  · rw [outerRight_range_finrank p hp]
    exact hn

def groupProjectedNative (s:S→K) (h:Q→K) (a b:P→K)
    (f:PlaneOutputSpace K S→ₗ[K] PlaneOutputSpace K S) :
    Matrix Q P K→ₗ[K] PlaneOutputSpace K S :=
  ((f.comp (rowLaneMap s a b)).comp (rowApply h))

theorem groupProjectedNative_finrank_le (s:S→K) (h:Q→K) (a b:P→K)
    (f:PlaneOutputSpace K S→ₗ[K] PlaneOutputSpace K S) :
    Module.finrank K (groupProjectedNative s h a b f).range≤
      Module.finrank K (f.comp (rowLaneMap s a b)).range := by
  apply Submodule.finrank_mono
  rintro y ⟨A,rfl⟩
  exact ⟨rowApply h A,rfl⟩

theorem group_lane_sylvester
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (G:Finset I) (a b:P→K) (t:Outside G→K) (l:K)
    (f:PlaneOutputSpace K S→ₗ[K] PlaneOutputSpace K S)
    (hf:isFibreProjector T G a b t l f)
    (s:S→K) (h:Q→K)
    (hG:∀ i∈G,T.beta (outerRightLin h s) i=0)
    (hβ:∀ i∈fibreLabels G t l,T.beta (outerRightLin h s) i≠0) :
    Module.finrank K (activeU T (fibreLabels G t l))+
      Module.finrank K (fibreWRange T G a b t l) ≤
      (fibreLabels G t l).card+
        Module.finrank K (f.comp (rowLaneMap s a b)).range := by
  classical
  let J := fibreLabels G t l
  let F := betaRestrict T.rotate.rotate J
  let w : {i // i∈J}→PlaneOutputSpace K S := fun i=>planeOutput a b (T.W i.val)
  let c : {i // i∈J}→K := fun i=>T.beta (outerRightLin h s) i.val
  let W : ({i // i∈J}→K)→ₗ[K] PlaneOutputSpace K S := bankMap (fun i=>c i • w i)
  have hfRank : Module.finrank K F.range=Module.finrank K (activeU T J) := by
    rw [betaRestrict_finrank]
    rfl
  have hwRank : Module.finrank K W.range=Module.finrank K (fibreWRange T G a b t l) := by
    rw [bankMap_range,weighted_span w c (fun i=>hβ i.val i.property),fibreWRange_eq_labelSpan]
    rfl
  have he : W.comp F=groupProjectedNative s h a b f := by
    apply LinearMap.ext
    intro A
    change (∑ i:{i // i∈J}, T.alpha A i.val • (c i • w i)) =
      f (rowLaneMap s a b (rowApply h A))
    rw [←rowLane_output]
    have hh := native_group_projection hT G a b t l f hf A (outerRightLin h s)
      (fun i hi=>by rw [hG i hi,mul_zero])
    rw [hh]
    simp_rw [smul_smul]
    exact (Finset.sum_subtype J (fun _=>Iff.rfl) (fun i:I=>(T.alpha A i*T.beta (outerRightLin h s) i) • planeOutput a b (T.W i))).symm
  have hh := sylvester_dim F W
  rw [hfRank,hwRank,he,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hh
  have hn:=groupProjectedNative_finrank_le s h a b f
  exact le_trans hh (Nat.add_le_add_left hn J.card)

theorem nonzero_lane_forces_U_rank4
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (H:Submodule K (P→K)) (hH:Module.finrank K H=2)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3)
    (G:Finset I) (a b k:P→K) (ha:a∈H) (hb:b∈H)
    (hk:k∈laneAnnihilator H) (hk0:k≠0)
    (t:Outside G→K) (j0:Outside G)
    (f:PlaneOutputSpace K S→ₗ[K] PlaneOutputSpace K S)
    (hf:isFibreProjector T G a b t (t j0) f)
    (s:S→K) (hG:∀ i∈G,∀ h:Q→K,T.beta (outerRightLin h s) i=0)
    (hj0:exteriorMaskLin T G k j0≠0)
    (h1:Module.finrank K (f.comp (rowLaneMap s a b)).range=1) :
    4≤Module.finrank K (activeU T (fibreLabels G t (t j0))) := by
  classical
  let L:= (dualAxis (f.comp (rowLaneMap s a b))).range
  have hle:=projected_lane_bank_le hT G a b t (t j0) f hf s hG
  have hdim : Module.finrank K (columnBank (Q:=Q) L)=3 := by
    rw [columnBank_finrank,dualAxis_finrank,hq,h1]
  have hLH:L≤H := by
    have hka := (Submodule.mem_dualAnnihilator (dotLin k)).mp hk a ha
    have hkb := (Submodule.mem_dualAnnihilator (dotLin k)).mp hk b hb
    rw [plane_eq_dotKer H hH hp k hk hk0]
    rintro v ⟨g,rfl⟩
    apply LinearMap.mem_ker.mpr
    change dotProduct k (dualAxis (f.comp (rowLaneMap s a b)) g)=0
    rw [dotProduct_comm,dualAxis_dot,LinearMap.comp_apply,rowLaneMap_zero_ann s a b k hka hkb,map_zero,map_zero]
  by_contra hh
  have he : columnBank (Q:=Q) L = activeU T (fibreLabels G t (t j0)) :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [hdim]; omega)
  have hU : T.U j0.val ∈ columnBank (Q:=Q) L := by
    rw [he]
    exact activeU_mem T _ _ ((mem_fibreLabels G t (t j0) j0.val).mpr ⟨j0,rfl,rfl⟩)
  have hzero (q:Q) : dotProduct k (fun p=>T.U j0.val p q)=0 :=
    (Submodule.mem_dualAnnihilator (dotLin k)).mp hk _ (hLH (hU q))
  apply hj0
  apply LinearMap.ext
  intro eta
  change dotProduct (fun q=>dotProduct k (fun p=>T.U j0.val p q)) eta=0
  rw [show (fun q=>dotProduct k (fun p=>T.U j0.val p q))=0 from funext hzero,zero_dotProduct]

#print axioms beta_outerRightLin_dot
#print axioms physicalFibre_full_rowbank
#print axioms groupProjectedNative_finrank_le
#print axioms group_lane_sylvester
#print axioms nonzero_lane_forces_U_rank4
end M3SharpPlane
