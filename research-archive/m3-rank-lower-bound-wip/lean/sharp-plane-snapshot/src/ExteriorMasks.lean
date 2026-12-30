import MaskSplitting

/-! Quotient-W relation code at nine-label plane equality. -/
open scoped BigOperators Matrix
namespace M3SharpPlane
open M3Foundation M3Conductor M3Native
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

def exteriorMaskLin (T:MatrixTape K P Q S I) (G:Finset I)
    (k:P→K) (i:{i // i∈Finset.univ \ G}) : (Q→K)→ₗ[K] K :=
  dotLin (fun q=>dotProduct k (fun p=>T.U i.val p q))

theorem exteriorMaskLin_apply (T:MatrixTape K P Q S I) (G:Finset I)
    (k:P→K) (i:{i // i∈Finset.univ \ G}) (eta:Q→K) :
    exteriorMaskLin T G k i eta=T.alpha (outerColumnLin eta k) i.val := by
  change dotProduct (fun q=>dotProduct k (fun p=>T.U i.val p q)) eta=_
  rw [dotProduct_comm]
  simp only [MatrixTape.alpha,MatrixTape.rotate,MatrixTape.gamma,outerColumnLin_apply,
    dotProduct,Finset.mul_sum]
  congr 1
  funext q
  congr 1
  funext p
  simp only [Matrix.vecMulVec_apply]
  ring

theorem dotLin_ne_zero_of_ne_zero {X:Type*} [Fintype X] (k:X→K) (hk:k≠0) :
    dotLin k ≠ 0 := by
  classical
  obtain ⟨j,hj⟩ := M3Pointcap.exists_nonzero_coord hk
  intro he
  have hh := LinearMap.congr_fun he (Pi.single j 1)
  change dotProduct k (Pi.single j 1)=0 at hh
  rw [dotProduct_comm,single_dotProduct,one_mul] at hh
  exact hj hh

theorem plane_eq_dotKer (H:Submodule K (P→K)) (hH:Module.finrank K H=2)
    (hp:Fintype.card P=3) (k:P→K) (hk:k∈laneAnnihilator H) (hk0:k≠0) :
    H=(dotLin k).ker := by
  apply Submodule.eq_of_le_of_finrank_le
  · intro v hv
    exact (Submodule.mem_dualAnnihilator (dotLin k)).mp hk v hv
  · have hs : Function.Surjective (dotLin k) := by
      apply LinearMap.surjective_of_ne_zero
      exact dotLin_ne_zero_of_ne_zero k hk0
    have hh := LinearMap.finrank_range_add_finrank_ker (dotLin k)
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,
      Module.finrank_fintype_fun_eq_card,hp] at hh
    omega

theorem exteriorMask_nonzero [Nonempty Q]
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21) (H:Submodule K (P→K)) (hH:Module.finrank K H=2)
    (G:Finset I) (hG:planeGroup T H G) (h9:G.card=9)
    (k:P→K) (hk:k∈laneAnnihilator H) (hk0:k≠0) :
    ∀ i:{i // i∈Finset.univ \ G}, exteriorMaskLin T G k i≠0 := by
  intro i hn
  have hiG := (Finset.mem_sdiff.mp i.property).2
  have hz : ∀ q,dotProduct k (fun p=>T.U i.val p q)=0 := by
    classical
    intro q
    have hh := LinearMap.congr_fun hn (Pi.single q 1)
    change dotProduct (fun q=>dotProduct k (fun p=>T.U i.val p q)) (Pi.single q 1)=0 at hh
    rw [dotProduct_comm,single_dotProduct,one_mul] at hh
    exact hh
  have hG' : planeGroup T H (insert i.val G) := by
    intro j hj q
    rcases Finset.mem_insert.mp hj with he|hj
    · subst j
      rw [plane_eq_dotKer H hH hp k hk hk0]
      exact hz q
    · exact hG j hj q
  have hc := weak_plane9 hT hp hq hs hr H hH (insert i.val G) hG'
  rw [Finset.card_insert_of_notMem hiG,h9] at hc
  omega

def exteriorWMap (T:MatrixTape K P Q S I) (G:Finset I) (a b:P→K) :
    ({i // i∈Finset.univ \ G}→K)→ₗ[K] ((S→K)×(S→K)) :=
  bankMap (fun i=>planeOutput a b (T.W i.val))

theorem exteriorWMap_range (T:MatrixTape K P Q S I) (G:Finset I) (a b:P→K) :
    (exteriorWMap T G a b).range=exteriorProjection T G a b := by
  rw [exteriorWMap,bankMap_range]
  rfl

theorem mask_times_beta_in_ker {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (H:Submodule K (P→K)) (G:Finset I) (hG:planeGroup T H G)
    (a b k:P→K) (ha:a∈H) (hb:b∈H)
    (hk:k∈laneAnnihilator H) (eta:Q→K) (B:Matrix S Q K) :
    diagLin (fun i=>exteriorMaskLin T G k i eta) (betaRestrict T (Finset.univ \ G) B)
      ∈ (exteriorWMap T G a b).ker := by
  classical
  let A := outerColumnLin eta k
  have hs : (∑ i ∈ Finset.univ \ G,(T.alpha A i*T.beta B i) • T.W i)=B*A := by
    rw [←hT.mul_eq]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hnot
    have hiG : i∈G := by simpa using hnot
    rw [alpha_plane_zero T H G hG k hk eta i hiG,zero_mul,zero_smul]
  have hka := (Submodule.mem_dualAnnihilator (dotLin k)).mp hk a ha
  have hkb := (Submodule.mem_dualAnnihilator (dotLin k)).mp hk b hb
  have hh := congrArg (planeOutput a b) hs
  rw [planeOutput_native_zero a b k hka hkb eta B,map_sum] at hh
  simp_rw [map_smul] at hh
  apply LinearMap.mem_ker.mpr
  change (∑ i : {i // i∈Finset.univ \ G},
    (exteriorMaskLin T G k i eta*T.beta B i.val) • planeOutput a b (T.W i.val))=0
  simp_rw [exteriorMaskLin_apply]
  exact (Finset.sum_subtype (Finset.univ \ G) (fun _=>Iff.rfl)
    (fun i:I=>(T.alpha A i*T.beta B i) • planeOutput a b (T.W i))).symm.trans hh

theorem mask_times_beta_eq_ker [Nonempty Q]
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21) (H:Submodule K (P→K))
    (G:Finset I) (hG:planeGroup T H G) (h9:G.card=9)
    (a b k:P→K) (ha:a∈H) (hb:b∈H)
    (hli:LinearIndependent K (![a,b]:Fin 2→P→K))
    (hk:k∈laneAnnihilator H) (hk0:k≠0) (eta:Q→K)
    (he:∀ i,exteriorMaskLin T G k i eta≠0) :
    (betaRestrict T (Finset.univ \ G)).range.map
      (diagLin (fun i=>exteriorMaskLin T G k i eta)) = (exteriorWMap T G a b).ker := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro v ⟨w,⟨B,rfl⟩,rfl⟩
    exact mask_times_beta_in_ker hT H G hG a b k ha hb hk eta B
  · obtain ⟨hD,_,_,_⟩ := plane_nine_dimensions hT hp hq hs hr H G hG h9 a b k ha hb hli hk hk0
    have hr' := LinearMap.finrank_range_add_finrank_ker (exteriorWMap T G a b)
    rw [exteriorWMap_range,hD,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hr'
    have hc : (Finset.univ \ G).card=Fintype.card I-9 := by
      simp [Finset.card_sdiff,h9]
    rw [hc] at hr'
    rw [←(Submodule.equivMapOfInjective _ (diagLin_injective _ he)
      (betaRestrict T (Finset.univ \ G)).range).finrank_eq,
      outside_beta_rank hT H G hG k hk hk0,hq,hs]
    omega

#print axioms exteriorMaskLin_apply
#print axioms plane_eq_dotKer
#print axioms exteriorMask_nonzero
#print axioms exteriorWMap_range
#print axioms mask_times_beta_in_ker
#print axioms mask_times_beta_eq_ker
end M3SharpPlane
