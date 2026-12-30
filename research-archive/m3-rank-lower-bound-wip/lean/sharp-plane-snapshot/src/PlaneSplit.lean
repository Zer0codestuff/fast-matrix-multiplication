import FibreSections

/-! Physical section splitter at exact plane-nine equality. The two
splittings act respectively on physical input B and on the restricted
exterior output W. -/
open scoped BigOperators Matrix
namespace M3SharpPlane
open M3Foundation M3Conductor M3Native
variable {K P Q S I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

abbrev Outside (G:Finset I) := {i // i∈Finset.univ \ G}

theorem exterior_mask_separation [Nonempty Q]
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21) (H:Submodule K (P→K)) (hH:Module.finrank K H=2)
    (G:Finset I) (hG:planeGroup T H G) (h9:G.card=9)
    (a b k:P→K) (ha:a∈H) (hb:b∈H)
    (hli:LinearIndependent K (![a,b]:Fin 2→P→K))
    (hk:k∈laneAnnihilator H) (hk0:k≠0) :
    ∃ eta0 eta1:Q→K,
      let p := exteriorMaskLin T G k
      let u : Outside G→K := fun i=>p i eta0
      let v : Outside G→K := fun i=>p i eta1
      (∀ j,u j≠0) ∧ (∀ j,v j≠0) ∧
      (∀ i j,v i/u i=v j/u j↔(u i)⁻¹ • p i=(u j)⁻¹ • p j) ∧
      (betaRestrict T (Finset.univ \ G)).range.map (diagLin u)=(exteriorWMap T G a b).ker ∧
      (betaRestrict T (Finset.univ \ G)).range.map (diagLin v)=(exteriorWMap T G a b).ker := by
  obtain ⟨eta0,eta1,hu,hv,hsep⟩ := exists_separating_masks (exteriorMaskLin T G k)
    (exteriorMask_nonzero hT hp hq hs hr H hH G hG h9 k hk hk0)
  exact ⟨eta0,eta1,hu,hv,hsep,
    mask_times_beta_eq_ker hT hp hq hs hr H G hG h9 a b k ha hb hli hk hk0 eta0 hu,
    mask_times_beta_eq_ker hT hp hq hs hr H G hG h9 a b k ha hb hli hk hk0 eta1 hv⟩

theorem diag_code_fibre_closed {J:Type*} [Fintype J]
    (D E:Submodule K (J→K)) (u v:J→K) (hu:∀ j,u j≠0)
    (hDu:D.map (diagLin u)=E) (hDv:D.map (diagLin v)=E) :
    ∀ l w, w∈D → fibreLin (fun i=>v i/u i) l w∈D :=
  fun l w hw=>fibrePart_mem D _ w hw (ratio_invariance D E u v hu hDu hDv) l

theorem diag_relation_fibre_closed {J:Type*} [Fintype J]
    (D E:Submodule K (J→K)) (u v:J→K) (hu:∀ j,u j≠0)
    (hDu:D.map (diagLin u)=E) (hDv:D.map (diagLin v)=E) :
    ∀ l w, w∈E → fibreLin (fun i=>v i/u i) l w∈E := by
  intro l w hw
  rw [←hDu] at hw
  obtain ⟨z,hz,rfl⟩ := hw
  rw [fibreLin_diagLin,←hDu]
  exact ⟨_,diag_code_fibre_closed D E u v hu hDu hDv l z hz,rfl⟩

theorem native_outside_zero_implies_Beta_zero_on_eta
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (H:Submodule K (P→K)) (G:Finset I) (hG:planeGroup T H G)
    (k:P→K) (hk:k∈laneAnnihilator H) (hk0:k≠0)
    (eta:Q→K) (B:Matrix S Q K)
    (hz:∀ i:Outside G,exteriorMaskLin T G k i eta*T.beta B i.val=0) :
    B.mulVec eta=0 := by
  classical
  have hh : B*outerColumnLin eta k=0 := by
    rw [←hT.mul_eq]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hiG:i∈G
    · rw [alpha_plane_zero T H G hG k hk eta i hiG,zero_mul,zero_smul]
    · have he:=hz ⟨i,Finset.mem_sdiff.mpr ⟨hi,hiG⟩⟩
      rw [exteriorMaskLin_apply] at he
      simp [he]
  obtain ⟨p,hp⟩ := M3Pointcap.exists_nonzero_coord hk0
  funext s
  have he := congrFun (congrFun hh s) p
  change (∑ q,B s q*(eta q*k p))=0 at he
  simp_rw [←mul_assoc,←Finset.sum_mul] at he
  change B.mulVec eta s*k p=0 at he
  exact (mul_eq_zero.mp he).resolve_right hp

/-- Any source matrix supported in a ratio fibre has a common physical
row, represented by that normalized mask; no classification of
invariant spaces beyond the diagonal splitter is needed. -/
theorem exterior_fibre_section_shape
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (H:Submodule K (P→K)) (G:Finset I) (hG:planeGroup T H G)
    (k:P→K) (hk:k∈laneAnnihilator H) (hk0:k≠0)
    (eta0:Q→K) (u t:Outside G→K)
    (hu:∀ j,u j=exteriorMaskLin T G k j eta0)
    (hu0:∀ j,u j≠0)
    (hsep:∀ i j,t i=t j→(u i)⁻¹ • exteriorMaskLin T G k i=
      (u j)⁻¹ • exteriorMaskLin T G k j)
    (j0:Outside G) (B:Matrix S Q K)
    (hB:∀ j:Outside G,t j≠t j0→T.beta B j.val=0) :
    B=outerRightLin (fun q=>(u j0)⁻¹ * dotProduct k (fun p=>T.U j0.val p q))
      (B.mulVec eta0) := by
  classical
  let φ : (Q→K)→ₗ[K] K := (u j0)⁻¹ • exteriorMaskLin T G k j0
  have hφ0 : φ eta0=1 := by
    change (u j0)⁻¹*exteriorMaskLin T G k j0 eta0=1
    rw [←hu,inv_mul_cancel₀ (hu0 j0)]
  have hz (eta:Q→K) (he:φ eta=0) : B.mulVec eta=0 := by
    apply native_outside_zero_implies_Beta_zero_on_eta hT H G hG k hk hk0 eta B
    intro j
    by_cases hj:t j=t j0
    · have hφ := LinearMap.congr_fun (hsep j j0 hj) eta
      change (u j)⁻¹*exteriorMaskLin T G k j eta=φ eta at hφ
      rw [he] at hφ
      have hh := (mul_eq_zero.mp hφ).resolve_left (inv_ne_zero (hu0 j))
      simp [hh]
    · simp [hB j hj]
  have hgeneral (eta:Q→K) : B.mulVec eta=φ eta • B.mulVec eta0 := by
    have hh : φ (eta-φ eta • eta0)=0 := by
      rw [map_sub,map_smul,smul_eq_mul,hφ0,mul_one,sub_self]
    have he := hz (eta-φ eta • eta0) hh
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,sub_eq_zero] at he
    exact he
  ext s q
  have hh := congrFun (hgeneral (Pi.single q 1)) s
  rw [Matrix.mulVec_single_one] at hh
  change B s q=φ (Pi.single q 1)*(B.mulVec eta0 s) at hh
  rw [hh]
  change φ (Pi.single q 1)*B.mulVec eta0 s=
    B.mulVec eta0 s*((u j0)⁻¹*dotProduct k (fun p=>T.U j0.val p q))
  have hf : φ (Pi.single q 1)=(u j0)⁻¹*dotProduct k (fun p=>T.U j0.val p q) := by
    change (u j0)⁻¹*dotProduct (fun q=>dotProduct k (fun p=>T.U j0.val p q)) (Pi.single q 1)=_
    rw [dotProduct_comm,single_dotProduct,one_mul]
  rw [hf,mul_comm]

def physicalFibre (T:MatrixTape K P Q S I) (G:Finset I)
    (t:Outside G→K) (l:K) : Submodule K (Matrix S Q K) :=
  (fibreSupported t l).comap (betaRestrict T (Finset.univ \ G))

theorem physicalFibre_rank_le_three
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (H:Submodule K (P→K)) (G:Finset I) (hG:planeGroup T H G)
    (k:P→K) (hk:k∈laneAnnihilator H) (hk0:k≠0)
    (eta0:Q→K) (u t:Outside G→K)
    (hu:∀ j,u j=exteriorMaskLin T G k j eta0)
    (hu0:∀ j,u j≠0)
    (hsep:∀ i j,t i=t j→(u i)⁻¹ • exteriorMaskLin T G k i=
      (u j)⁻¹ • exteriorMaskLin T G k j)
    (j0:Outside G) :
    Module.finrank K (physicalFibre T G t (t j0)) ≤ Fintype.card S := by
  let M := physicalFibre T G t (t j0)
  let f := (rightApply eta0 : Matrix S Q K→ₗ[K] (S→K)).domRestrict M
  have hi : Function.Injective f := by
    intro B C hBC
    apply Subtype.ext
    have hB:=exterior_fibre_section_shape hT H G hG k hk hk0 eta0 u t hu hu0 hsep j0 B.val B.property
    have hC:=exterior_fibre_section_shape hT H G hG k hk hk0 eta0 u t hu hu0 hsep j0 C.val C.property
    rw [hB,hC]
    exact congrArg _ hBC
  have hh:=LinearMap.finrank_le_finrank_of_injective hi
  rwa [Module.finrank_fintype_fun_eq_card] at hh

theorem physicalFibre_map (T:MatrixTape K P Q S I) (G:Finset I)
    (t:Outside G→K) (l:K) :
    (physicalFibre T G t l).map (betaRestrict T (Finset.univ \ G)) =
      (betaRestrict T (Finset.univ \ G)).range ⊓ fibreSupported t l := by
  ext v
  constructor
  · rintro ⟨B,hB,rfl⟩
    exact ⟨⟨B,rfl⟩,hB⟩
  · rintro ⟨⟨B,rfl⟩,hB⟩
    exact ⟨B,hB,rfl⟩

theorem physicalFibre_rank_budget
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (H:Submodule K (P→K)) (G:Finset I) (hG:planeGroup T H G)
    (a b k:P→K) (hk:k∈laneAnnihilator H) (hk0:k≠0)
    (u t:Outside G→K) (hu:∀ j,u j≠0)
    (hD:(betaRestrict T (Finset.univ \ G)).range.map (diagLin u)=(exteriorWMap T G a b).ker)
    (l:K) :
    Module.finrank K ((fibreSupported t l).map (exteriorWMap T G a b))+
      Module.finrank K (physicalFibre T G t l)=Nat.card {j:Outside G // t j=l} := by
  have h1 := (Submodule.equivMapOfInjective _ (outside_beta_injective hT H G hG k hk hk0)
      (physicalFibre T G t l)).finrank_eq
  rw [physicalFibre_map] at h1
  rw [h1,diag_map_intersection_finrank _ _ u t l hu hD]
  exact map_fibre_rank (exteriorWMap T G a b) t l

#print axioms exterior_mask_separation
#print axioms diag_code_fibre_closed
#print axioms diag_relation_fibre_closed
#print axioms native_outside_zero_implies_Beta_zero_on_eta
#print axioms exterior_fibre_section_shape
#print axioms physicalFibre_rank_le_three
#print axioms physicalFibre_rank_budget
end M3SharpPlane
