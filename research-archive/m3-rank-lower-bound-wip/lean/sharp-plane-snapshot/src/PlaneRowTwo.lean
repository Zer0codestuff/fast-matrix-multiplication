import GroupRank

/-! The row-aggregate-two branch of sharp plane capacity: a nonzero
exterior native row-lane projection requires a full physical section,
which instead forces that projection to have rank two. -/
open scoped BigOperators Matrix
namespace M3SharpPlane
open M3Foundation M3Conductor M3Native
variable {K P Q S I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

theorem rowPlane_mulVec_zero (R:Submodule K (S→K)) (s:S→K)
    (hs:s∈laneAnnihilator R) (V:Matrix Q S K) (hV:V∈rowOnlyBank R) :
    V.mulVec s=0 := by
  funext q
  change dotProduct (fun j=>V q j) s=0
  rw [dotProduct_comm]
  exact (Submodule.mem_dualAnnihilator (dotLin s)).mp hs _ (hV q)

theorem rowPlane_mulVec_nonzero (R:Submodule K (S→K)) (hR:Module.finrank K R=2)
    (hs:Fintype.card S=3) (s:S→K) (hsa:s∈laneAnnihilator R) (hs0:s≠0)
    (V:Matrix Q S K) (hV:V∉rowOnlyBank R) :
    V.mulVec s≠0 := by
  intro he
  apply hV
  intro q
  rw [plane_eq_dotKer R hR hs s hsa hs0]
  apply LinearMap.mem_ker.mpr
  have hh:=congrFun he q
  change dotProduct (fun j=>V q j) s=0 at hh
  change dotProduct s (fun j=>V q j)=0
  simpa [dotProduct_comm] using hh

theorem exists_generic_laneB (T:MatrixTape K P Q S I) (G:Finset I)
    (s:S→K) (hn:∀ i:Outside G,(T.V i.val).mulVec s≠0) :
    ∃ h:Q→K,∀ i:Outside G,T.beta (outerRightLin h s) i.val≠0 := by
  classical
  let F : Outside G→(Q→K)→ₗ[K] K := fun i=>dotLin ((T.V i.val).mulVec s)
  obtain ⟨h,hh⟩:=exists_avoid_fintype (fun i=>(F i).ker)
    (fun i=>proper_ker_of_ne_zero _ (dotLin_ne_zero_of_ne_zero _ (hn i)))
  refine ⟨h,fun i hi=>hh i (LinearMap.mem_ker.mpr ?_)⟩
  rw [beta_outerRightLin_dot,dotProduct_comm] at hi
  exact hi

theorem exterior_native_from_B_support {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (G:Finset I) (B:Matrix S Q K) (hB:∀ i∈G,T.beta B i=0)
    (A:Matrix Q P K) :
    B*A∈exteriorW T (Finset.univ \ G) := by
  classical
  rw [←hT.mul_eq]
  apply Submodule.sum_mem
  intro i hi
  by_cases hiG:i∈G
  · rw [hB i hiG,mul_zero,zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨i,Finset.mem_sdiff.mpr ⟨hi,hiG⟩⟩,rfl⟩)

theorem rowLaneMap_mem_exterior [Nonempty Q]
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (G:Finset I) (a b:P→K) (s:S→K)
    (hB:∀ i∈G,∀ h:Q→K,T.beta (outerRightLin h s) i=0)
    (r:P→K) : rowLaneMap s a b r∈exteriorProjection T G a b := by
  classical
  let q:Q:=Classical.choice inferInstance
  let h:Q→K:=Pi.single q 1
  have he : (outerRightLin h s)*(outerColumnLin h r)=outerColumnLin s r := by
    ext j p
    change ∑ q',s j*(Pi.single q (1:K):Q→K) q'*
      ((Pi.single q (1:K):Q→K) q'*r p)=s j*r p
    simp [Pi.single_apply,mul_ite,ite_mul]
  rw [←exteriorW_map_planeOutput]
  refine ⟨(outerRightLin h s)*(outerColumnLin h r),
    exterior_native_from_B_support hT G _ (fun i hi=>hB i hi h) _,?_⟩
  rw [he]
  rfl

theorem full_section_forces_lane_fixed
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (G:Finset I) (a b:P→K) (t:Outside G→K) (l:K)
    (f:PlaneOutputSpace K S→ₗ[K] PlaneOutputSpace K S)
    (hf:isFibreProjector T G a b t l f)
    (s:S→K) (hB:∀ i∈G,∀ h:Q→K,T.beta (outerRightLin h s) i=0)
    (p:Q→K) (hp:p≠0)
    (hsection:physicalFibre T G t l=(outerRightLin (K:=K) (P:=S) p).range) :
    f.comp (rowLaneMap s a b)=rowLaneMap s a b := by
  classical
  let B:=outerRightLin p s
  have hBp : B∈physicalFibre T G t l := by rw [hsection]; exact ⟨s,rfl⟩
  have hkill : ∀ i∉fibreLabels G t l,T.beta B i=0 := by
    intro i hi
    by_cases hiG:i∈G
    · exact hB i hiG p
    · let j:Outside G:=⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hiG⟩⟩
      have hj:t j≠l := fun he=>hi ((mem_fibreLabels G t l i).mpr ⟨j,rfl,he⟩)
      exact hBp j hj
  apply LinearMap.ext
  intro r
  obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hp
  let A:Matrix Q P K:=outerColumnLin ((p q)⁻¹ • Pi.single q 1) r
  have hA : B*A=outerColumnLin s r := by
    ext j z
    change ∑ q',s j*p q'*(((p q)⁻¹*(Pi.single q (1:K):Q→K) q')*r z)=s j*r z
    simp [Pi.single_apply,mul_ite,ite_mul,hq,mul_assoc]
  have hsum : (∑ i∈fibreLabels G t l,(T.alpha A i*T.beta B i) • T.W i)=B*A := by
    rw [←hT.mul_eq]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hnot
    rw [hkill i hnot,mul_zero,zero_smul]
  have hy : rowLaneMap s a b r∈fibreWRange T G a b t l := by
    rw [fibreWRange_eq_labelSpan]
    change planeOutput a b (outerColumnLin s r)∈_
    rw [←hA,←hsum,map_sum]
    simp_rw [map_smul]
    exact Submodule.sum_mem _ (fun i hi=>Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩))
  exact fibreProjector_eq_on_fibre T G a b t l f hf _ hy

theorem plane_nine_rowTwo_impossible [Nonempty P] [Nonempty Q] [Nonempty S]
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21)
    (H:Submodule K (P→K)) (hH:Module.finrank K H=2)
    (G:Finset I) (hG:planeGroup T H G) (h9:G.card=9)
    (a b k:P→K) (ha:a∈H) (hb:b∈H)
    (hli:LinearIndependent K (![a,b]:Fin 2→P→K))
    (hk:k∈laneAnnihilator H) (hk0:k≠0)
    (hrow:Module.finrank K (rowAggregate (planeTestSpace T G a b))=2) : False := by
  classical
  obtain ⟨_,hE,hEs,_⟩ := plane_nine_dimensions hT hp hq hs hr H G hG h9 a b k ha hb hli hk hk0
  let R:=rowAggregate (planeTestSpace T G a b)
  have hAnn:=laneAnnihilator_finrank R
  change Module.finrank K (laneAnnihilator R)+Module.finrank K R=Fintype.card S at hAnn
  have hAnn1:Module.finrank K (laneAnnihilator R)=1 := by
    change Module.finrank K R=2 at hrow
    omega
  have hAnn0:laneAnnihilator R≠⊥ := by
    intro he
    rw [he,finrank_bot] at hAnn1
    omega
  obtain ⟨s,hsa,hs0⟩ := (Submodule.ne_bot_iff _).mp hAnn0
  have hV := native_three_rowPlane hT (planeTestSpace T G a b) hp hq hs hE G hEs h9
  have hBV : ∀ i∈G,∀ h:Q→K,T.beta (outerRightLin h s) i=0 := by
    intro i hi h
    rw [beta_outerRightLin_dot,rowPlane_mulVec_zero R s hsa _ (hV i hi),dotProduct_zero]
  have hVout := exterior_not_rowPlane hT (planeTestSpace T G a b) hp hq hs hr hE hrow G hEs h9
  obtain ⟨h,hβ⟩ := exists_generic_laneB T G s
    (fun i=>rowPlane_mulVec_nonzero R hrow hs s hsa hs0 _ (hVout i))
  obtain ⟨eta0,eta1,hu0,hv0,hsep,hDu,hDv⟩ :=
    exterior_mask_separation hT hp hq hs hr H hH G hG h9 a b k ha hb hli hk hk0
  let u:Outside G→K := fun i=>exteriorMaskLin T G k i eta0
  let v:Outside G→K := fun i=>exteriorMaskLin T G k i eta1
  let t:Outside G→K := fun i=>v i/u i
  let f : K→PlaneOutputSpace K S→ₗ[K] PlaneOutputSpace K S :=
    fun l=>Classical.choose (exists_fibreProjector T G a b u v hu0 hDu hDv l)
  have hf (l:K):isFibreProjector T G a b t l (f l) :=
    Classical.choose_spec (exists_fibreProjector T G a b u v hu0 hDu hDv l)
  have hrank:=rowLaneMap_finrank_two s hs0 a b hli
  have hne: (rowLaneMap s a b).range≠⊥ := by
    intro he
    rw [he,finrank_bot] at hrank
    omega
  obtain ⟨_,⟨r,rfl⟩,hr0⟩ := (Submodule.ne_bot_iff _).mp hne
  obtain ⟨j0,hf0⟩:=exists_nonzero_fibreProjection T G a b t f hf
    (rowLaneMap s a b r) (rowLaneMap_mem_exterior hT G a b s hBV r) hr0
  let L := (f (t j0)).comp (rowLaneMap s a b)
  have hL0 : L.range≠⊥ := by
    intro he
    have hh:L r∈L.range:=⟨r,rfl⟩
    rw [he] at hh
    exact hf0 hh
  have hLpos:0<Module.finrank K L.range := by
    by_contra hn
    exact hL0 (Submodule.finrank_eq_zero.mp (by omega))
  have hsep' : ∀ i j,t i=t j→(u i)⁻¹ • exteriorMaskLin T G k i=
      (u j)⁻¹ • exteriorMaskLin T G k j := fun i j hij=>(hsep i j).mp hij
  have hj0 := exteriorMask_nonzero hT hp hq hs hr H hH G hG h9 k hk hk0 j0
  have hm:=fibreLabels_le_five hT hp hq hs hr H G hG h9 k hk hk0 u t hu0 hsep' j0 hj0
  have hmass := projected_lane_mass hT G a b t (t j0) (f (t j0)) (hf _) s hBV
  rw [hq] at hmass
  change 3*Module.finrank K L.range≤_ at hmass
  have hL1:Module.finrank K L.range=1 := by omega
  have hU4:=nonzero_lane_forces_U_rank4 hT H hH hp hq G a b k ha hb hk hk0 t j0
    (f (t j0)) (hf _) s hBV hj0 hL1
  have hSyl := group_lane_sylvester hT G a b t (t j0) (f (t j0)) (hf _) s h
    (fun i hi=>hBV i hi h) (fun i hi=>by
      obtain ⟨j,rfl,_⟩:=(mem_fibreLabels G t (t j0) i).mp hi
      exact hβ j)
  change _ ≤ _+Module.finrank K L.range at hSyl
  have hBudget:=physicalFibre_rank_budget hT H G hG a b k hk hk0 u t hu0 hDu (t j0)
  rw [←fibreLabels_card G t (t j0)] at hBudget
  change Module.finrank K (fibreWRange T G a b t (t j0)) +
    Module.finrank K (physicalFibre T G t (t j0)) = _ at hBudget
  have hn : Fintype.card S ≤ Module.finrank K (physicalFibre T G t (t j0)) := by omega
  obtain ⟨p,hp0,hsection⟩:=physicalFibre_full_rowbank hT H G hG k hk hk0 eta0 u t
    (fun _=>rfl) hu0 hsep' j0 hn
  have he:=full_section_forces_lane_fixed hT G a b t (t j0) (f (t j0)) (hf _)
    s hBV p hp0 hsection
  change L=rowLaneMap s a b at he
  rw [he,hrank] at hL1
  omega

#print axioms rowPlane_mulVec_zero
#print axioms rowPlane_mulVec_nonzero
#print axioms exists_generic_laneB
#print axioms rowLaneMap_mem_exterior
#print axioms full_section_forces_lane_fixed
#print axioms plane_nine_rowTwo_impossible
end M3SharpPlane
