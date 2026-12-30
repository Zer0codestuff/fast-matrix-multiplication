import NineStations

/-! Terminal full-row-aggregate branch. Three independent native
station probes force a full physical section and a three-dimensional
quotient image on a single exterior fibre, requiring six labels. -/
open scoped BigOperators Matrix
namespace M3SharpPlane
open M3Foundation M3Conductor M3Native Module
variable {K P Q S I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

theorem choose_probe_covector (H:Submodule K (P→K)) (hH:Module.finrank K H=2)
    (a b x:P→K) (ha:a∈H) (hb:b∈H) (hx:x∈H) (hx0:x≠0)
    (hli:LinearIndependent K (![a,b]:Fin 2→P→K)) :
    ∃ l:P→K,dotProduct l x=0 ∧ (dotProduct l a≠0 ∨ dotProduct l b≠0) := by
  obtain ⟨v,hv,hvi,_⟩:=pair_basis_of_nonzero H hH x hx hx0
  obtain ⟨l,y,hlv,hlx,_,_⟩:=dual_pair v x hvi
  refine ⟨l,hlx,?_⟩
  by_contra! hh
  have hspan : Submodule.span K (Set.range (![a,b]:Fin 2→P→K))=H := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      fin_cases j <;> assumption
    · rw [finrank_span_eq_card hli,Fintype.card_fin,hH]
  have hker : H≤(dotLin l).ker := by
    rw [←hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact hh.1
    · exact hh.2
  have hz : dotProduct l v=0:=hker hv
  rw [hlv] at hz
  exact one_ne_zero hz

theorem outer_pair_mul (s:S→K) (r theta:Q→K) (l:P→K) :
    (outerRightLin r s)*(outerColumnLin theta l)=
      dotProduct r theta • outerColumnLin s l := by
  ext j p
  change ∑ q,(s j*r q)*(theta q*l p)=dotProduct r theta*(s j*l p)
  simp only [dotProduct,Finset.sum_mul]
  congr 1
  funext q
  ring

theorem station_old_products_zero (T:MatrixTape K P Q S I)
    (G:Finset I) (ts:Basis (Fin 3) K (S→K))
    (axis:Fin 3→P→K)
    (hU:∀ j,colPoint T (axis j) (activeSlice T (Matrix.vecMulVec (axis j) (basisRow ts j))))
    (hV:∀ j,∀ i∈activeSlice T (Matrix.vecMulVec (axis j) (basisRow ts j)),
      T.V i∈(outerRightLin (K:=K) (P:=Q) (basisRow ts j)).range)
    (hG:G=Finset.univ.biUnion (fun j=>activeSlice T (Matrix.vecMulVec (axis j) (basisRow ts j))))
    (j:Fin 3) (l:P→K) (hl:dotProduct l (axis j)=0) (r theta:Q→K) :
    ∀ i∈G,T.alpha (outerColumnLin theta l) i*T.beta (outerRightLin r (ts j)) i=0 := by
  classical
  intro i hi
  rw [hG] at hi
  obtain ⟨k,_,hk⟩:=Finset.mem_biUnion.mp hi
  by_cases hkj:k=j
  · subst k
    have hplane:planeGroup T (K∙axis j) (activeSlice T (Matrix.vecMulVec (axis j) (basisRow ts j))) := by
      intro i hi q
      obtain ⟨c,hc⟩:=hU j i hi q
      exact Submodule.mem_span_singleton.mpr ⟨c,by funext p;exact (hc p).symm⟩
    have hlin : l∈laneAnnihilator (K∙axis j) := by
      apply (Submodule.mem_dualAnnihilator (dotLin l)).mpr
      intro v hv
      obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hv
      simp [dotLin,dotProduct_smul,hl]
    rw [alpha_plane_zero T _ _ hplane l hlin theta i hk,zero_mul]
  · obtain ⟨v,hv⟩:=hV k i hk
    have hz : (T.V i).mulVec (ts j)=0 := by
      rw [←hv]
      change (Matrix.vecMulVec v (basisRow ts k)).mulVec (ts j)=0
      rw [vecMulVec_mulVec_row,basisRow_dot,if_neg hkj,zero_smul]
    rw [beta_outerRightLin_dot,hz,dotProduct_zero,mul_zero]

theorem rowProbe_independent (ts:Basis (Fin 3) K (S→K)) (a b:P→K)
    (l:Fin 3→P→K) (hl:∀ j,dotProduct (l j) a≠0 ∨ dotProduct (l j) b≠0) :
    LinearIndependent K (fun j=>rowLaneMap (ts j) a b (l j)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have ha : (∑ j,(c j*dotProduct (l j) a) • ts j)=0 := by
    have hh:=congrArg Prod.fst hc
    simpa [rowLaneMap_apply,Prod.fst_sum,Prod.smul_fst,smul_smul] using hh
  have hb : (∑ j,(c j*dotProduct (l j) b) • ts j)=0 := by
    have hh:=congrArg Prod.snd hc
    simpa [rowLaneMap_apply,Prod.snd_sum,Prod.smul_snd,smul_smul] using hh
  have h1:=Fintype.linearIndependent_iff.mp ts.linearIndependent _ ha
  have h2:=Fintype.linearIndependent_iff.mp ts.linearIndependent _ hb
  intro j
  rcases hl j with h|h
  · exact (mul_eq_zero.mp (h1 j)).resolve_right h
  · exact (mul_eq_zero.mp (h2 j)).resolve_right h

theorem exterior_native_of_products_zero {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (G:Finset I) (A:Matrix Q P K) (B:Matrix S Q K)
    (hG:∀ i∈G,T.alpha A i*T.beta B i=0) :
    B*A∈exteriorW T (Finset.univ \ G) := by
  rw [←hT.mul_eq]
  apply Submodule.sum_mem
  intro i hi
  by_cases hiG:i∈G
  · rw [hG i hiG,zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨i,Finset.mem_sdiff.mpr ⟨hi,hiG⟩⟩,rfl⟩)

theorem exists_dot_one (r:Q→K) (hr:r≠0) : ∃ theta:Q→K,dotProduct r theta=1 := by
  classical
  obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hr
  refine ⟨(r q)⁻¹ • Pi.single q 1,?_⟩
  rw [dotProduct_smul,dotProduct_comm r (Pi.single q 1),single_dotProduct,one_mul,smul_eq_mul,inv_mul_cancel₀ hq]

theorem plane_nine_rowThree_impossible [Nonempty P] [Nonempty Q] [Nonempty S]
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21)
    (H:Submodule K (P→K)) (hH:Module.finrank K H=2)
    (G:Finset I) (hG:planeGroup T H G) (h9:G.card=9)
    (a b k:P→K) (ha:a∈H) (hb:b∈H)
    (hli:LinearIndependent K (![a,b]:Fin 2→P→K))
    (hk:k∈laneAnnihilator H) (hk0:k≠0)
    (hrow:Module.finrank K (rowAggregate (planeTestSpace T G a b))=3) : False := by
  classical
  obtain ⟨_,hE,hEs,hcol⟩:=plane_nine_dimensions hT hp hq hs hr H G hG h9 a b k ha hb hli hk hk0
  obtain ⟨ts,axis,hA,hC,hU,hV,hUnion⟩:=exists_three_stations hT hp hq hs hr G
    (planeTestSpace T G a b) hEs h9 hE hrow
  have haH (j:Fin 3):axis j∈H := by
    obtain ⟨s,hs⟩:=M3Pointcap.exists_nonzero_coord (basisRow_ne_zero ts j)
    have hm:(fun p=>Matrix.vecMulVec (axis j) (basisRow ts j) p s)∈colAggregate (planeTestSpace T G a b) :=
      Submodule.subset_span ⟨_,hC j,s,rfl⟩
    have hh:=H.smul_mem ((basisRow ts j s)⁻¹) (hcol hm)
    convert hh using 1
    funext p
    simp [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
  choose l hl0 hl1 using (fun j=>choose_probe_covector H hH a b (axis j) ha hb (haH j) (hA j) hli)
  let D:Fin 3→PlaneOutputSpace K S:=fun j=>rowLaneMap (ts j) a b (l j)
  have hDli:LinearIndependent K D:=rowProbe_independent ts a b l hl1
  have hkill (j:Fin 3) (r theta:Q→K) :
      ∀ i∈G,T.alpha (outerColumnLin theta (l j)) i*T.beta (outerRightLin r (ts j)) i=0 :=
    station_old_products_zero T G ts axis hU hV hUnion j _ (hl0 j) r theta
  obtain ⟨q0,hq0⟩ := M3Pointcap.exists_nonzero_coord (show (Pi.single (Classical.choice ‹Nonempty Q›) (1:K):Q→K)≠0 by simp)
  let r0:Q→K:=Pi.single q0 1
  have hDmem (j:Fin 3):D j∈exteriorProjection T G a b := by
    have hdot:dotProduct r0 r0=1 := by simp [r0]
    have hw := exterior_native_of_products_zero hT G (outerColumnLin r0 (l j)) (outerRightLin r0 (ts j)) (hkill j r0 r0)
    rw [outer_pair_mul,hdot,one_smul] at hw
    rw [←exteriorW_map_planeOutput]
    exact ⟨_,hw,rfl⟩
  obtain ⟨eta0,eta1,hu0,hv0,hsep,hDu,hDv⟩ :=
    exterior_mask_separation hT hp hq hs hr H hH G hG h9 a b k ha hb hli hk hk0
  let u:Outside G→K := fun i=>exteriorMaskLin T G k i eta0
  let v:Outside G→K := fun i=>exteriorMaskLin T G k i eta1
  let t:Outside G→K := fun i=>v i/u i
  let f : K→PlaneOutputSpace K S→ₗ[K] PlaneOutputSpace K S :=
    fun l=>Classical.choose (exists_fibreProjector T G a b u v hu0 hDu hDv l)
  have hf (l:K):isFibreProjector T G a b t l (f l) :=
    Classical.choose_spec (exists_fibreProjector T G a b u v hu0 hDu hDv l)
  obtain ⟨j0,hf0⟩:=exists_nonzero_fibreProjection T G a b t f hf (D 0) (hDmem 0) (hDli.ne_zero 0)
  let c := t j0
  let g := betaRestrict T (Finset.univ \ G)
  have hgi:=outside_beta_injective hT H G hG k hk hk0
  have hgF : ∀ w∈g.range,fibreLin t c w∈g.range :=
    fun w hw=>diag_code_fibre_closed _ _ u v hu0 hDu hDv c w hw
  let Bproj:=sourceFibre g hgi t c hgF
  let F: (Q→K)→ₗ[K] Matrix S Q K := Bproj.comp (outerColumnLin (ts 0))
  have hFmem : F.range≤physicalFibre T G t c := by
    rintro B ⟨r,rfl⟩
    change g (Bproj (outerColumnLin (ts 0) r))∈fibreSupported t c
    rw [sourceFibre_coeff]
    exact fibrePart_supported t _ c
  have hFker:F.ker=⊥ := by
    apply le_antisymm _ bot_le
    intro r hrF
    have hr0:=LinearMap.mem_ker.mp hrF
    have hzero (i:I) (hi:i∈fibreLabels G t c):
        T.beta (outerRightLin r (ts 0)) i=0 := by
      obtain ⟨j,rfl,hj⟩:=(mem_fibreLabels G t c i).mp hi
      have hh:=congrFun (sourceFibre_coeff g hgi t c hgF (outerColumnLin (ts 0) r)) j
      change g (F r) j=fibrePart t c (g (outerColumnLin (ts 0) r)) j at hh
      rw [hr0,map_zero,Pi.zero_apply] at hh
      have he:outerColumnLin (ts 0) r=outerRightLin r (ts 0) := rfl
      simpa [fibrePart,hj,g,betaRestrict,he] using hh.symm
    change r=0
    by_contra hrn
    obtain ⟨theta,hθ⟩:=exists_dot_one r hrn
    have hh:=native_group_projection hT G a b t c (f c) (hf c)
      (outerColumnLin theta (l 0)) (outerRightLin r (ts 0)) (hkill 0 r theta)
    rw [outer_pair_mul,hθ,one_smul] at hh
    have hz:(∑ i∈fibreLabels G t c,
      (T.alpha (outerColumnLin theta (l 0)) i*T.beta (outerRightLin r (ts 0)) i) • planeOutput a b (T.W i))=0 :=
      Finset.sum_eq_zero (fun i hi=>by rw [hzero i hi,mul_zero,zero_smul])
    rw [hz] at hh
    exact hf0 hh
  have hFr:=LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hFker)
  rw [Module.finrank_fintype_fun_eq_card,hq] at hFr
  have hN:=Submodule.finrank_mono hFmem
  rw [hFr] at hN
  have hn:Fintype.card S≤Module.finrank K (physicalFibre T G t c):=by omega
  have hsep' : ∀ i j,t i=t j→(u i)⁻¹ • exteriorMaskLin T G k i=
      (u j)⁻¹ • exteriorMaskLin T G k j := fun i j hij=>(hsep i j).mp hij
  obtain ⟨p,hp0,hsec⟩:=physicalFibre_full_rowbank hT H G hG k hk hk0 eta0 u t
    (fun _=>rfl) hu0 hsep' j0 hn
  obtain ⟨theta,hθ⟩:=exists_dot_one p hp0
  have hDg (j:Fin 3):D j∈fibreWRange T G a b t c := by
    let B:=outerRightLin p (ts j)
    let A:=outerColumnLin theta (l j)
    have hB:B∈physicalFibre T G t c := by rw [hsec];exact ⟨ts j,rfl⟩
    have hβkill (i:I) (hi:i∈Finset.univ \ G) (hn:i∉fibreLabels G t c) :
        T.beta B i=0 := by
      let z:Outside G:=⟨i,hi⟩
      exact hB z (fun he=>hn ((mem_fibreLabels G t c i).mpr ⟨z,rfl,he⟩))
    have hsum:(∑ i∈fibreLabels G t c,(T.alpha A i*T.beta B i) • T.W i)=B*A := by
      rw [←hT.mul_eq]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi hnot
      by_cases hiG:i∈G
      · rw [hkill j p theta i hiG,zero_smul]
      · rw [hβkill i (Finset.mem_sdiff.mpr ⟨hi,hiG⟩) hnot,mul_zero,zero_smul]
    have he:B*A=outerColumnLin (ts j) (l j) := by rw [outer_pair_mul,hθ,one_smul]
    rw [fibreWRange_eq_labelSpan]
    change planeOutput a b (outerColumnLin (ts j) (l j))∈_
    rw [←he,←hsum,map_sum]
    simp_rw [map_smul]
    exact Submodule.sum_mem _ (fun i hi=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩))
  have hW := Submodule.finrank_mono (Submodule.span_le.mpr (show Set.range D ⊆ fibreWRange T G a b t c from by
    rintro _ ⟨j,rfl⟩; exact hDg j))
  rw [finrank_span_eq_card hDli,Fintype.card_fin] at hW
  have hbudget:=physicalFibre_rank_budget hT H G hG a b k hk hk0 u t hu0 hDu c
  rw [←fibreLabels_card G t c] at hbudget
  change Module.finrank K (fibreWRange T G a b t c)+Module.finrank K (physicalFibre T G t c)=_ at hbudget
  have hj0:=exteriorMask_nonzero hT hp hq hs hr H hH G hG h9 k hk hk0 j0
  have hcap:=fibreLabels_le_five hT hp hq hs hr H G hG h9 k hk hk0 u t hu0 hsep' j0 hj0
  change (fibreLabels G t c).card≤5 at hcap
  omega

#print axioms choose_probe_covector
#print axioms outer_pair_mul
#print axioms station_old_products_zero
#print axioms rowProbe_independent
#print axioms exterior_native_of_products_zero
#print axioms plane_nine_rowThree_impossible
end M3SharpPlane
