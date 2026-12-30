import CapFiveColoop
/-! Four-dimensional native test space, at most eleven labels and distinct
nonproportional coefficient forms. The rank-one and regular-pencil arguments
use the common coloop obstruction; no classification of defective pencils. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem single_missing_identity [DecidableEq I] (G J : Finset I) (hJ : J⊆G)
    (h : (G\J).card=1) : ∃ i∈G,J=G.erase i := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
  have him : i∈G\J := by rw [hi]; exact Finset.mem_singleton_self _
  have hiG : i∈G := (Finset.mem_sdiff.mp him).1
  refine ⟨i,hiG,?_⟩
  ext j
  constructor
  · intro hj
    have hne : j≠i := fun he=>by
      subst j
      exact (Finset.mem_sdiff.mp him).2 hj
    exact Finset.mem_erase.mpr ⟨hne,hJ hj⟩
  · intro hj
    by_contra hn
    have hm : j∈G\J := Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hj).2,hn⟩
    exact (Finset.mem_erase.mp hj).1 (Finset.mem_singleton.mp (hi ▸ hm))

theorem native_four_full_distinct_impossible {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (G : Finset I) (E : Submodule K (Matrix P S K)) (hE : supported T G E)
    (h4 : Module.finrank K E=4)
    (hc : Module.finrank K (colAggregate E)=3)
    (hr : Module.finrank K (rowAggregate E)=3)
    (h11 : G.card≤11)
    (hn : ∀ i∈G,coeffForm T E i≠0)
    (hnp : ∀ i∈G,∀ j∈G,i≠j→∀ c:K,coeffForm T E j≠c • coeffForm T E i) :
    False := by
  classical
  let G' := G
  have hG' := hE
  have hG'n := hn
  have h10 : G'.card≤11 := h11
  obtain ⟨A,hA⟩ := generic_coeff_nonzero T G' E hG'n
  have hAA : activeSlice T A.val=G' := by
    apply Finset.Subset.antisymm (activeSlice_subset G' hG' A.property)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,hA i hi⟩
  have hA_dim := native_test_active_loss h G' E hG' A.val A.property
  rw [hq,hc,hr,hAA,Nat.sub_self,add_zero] at hA_dim
  have hAmax := Submodule.finrank_le A.val.mulVecLin.range
  rw [Module.finrank_fintype_fun_eq_card,hp] at hAmax
  have hA_r : Module.finrank K A.val.mulVecLin.range=3 := by omega
  have hsurj : Function.Surjective A.val.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card,hp,hA_r]
  have hdim : Module.finrank K (S→K)=Module.finrank K (P→K) := by
    simp [Module.finrank_fintype_fun_eq_card,hp,hs]
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  let L := LinearEquiv.ofBijective A.val.mulVecLin ⟨hinj,hsurj⟩
  let F : I×I → E →ₗ[K] K := fun ij => pencilForm (coeffForm T E ij.1) (coeffForm T E ij.2) A
  let J := (G'.product G').filter (fun ij => ij.1≠ij.2)
  have hJ : ∀ ij∈J,(F ij).ker≠⊤ := by
    intro ij hij he
    have him := Finset.mem_filter.mp hij
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp him.1
    exact pencilForm_nonzero _ _ A (hA ij.1 hi)
      (hnp ij.1 hi ij.2 hj him.2) (LinearMap.ker_eq_top.mp he)
  obtain ⟨D,hD⟩ := exists_avoid_finset J (fun ij => (F ij).ker) hJ
  have hcross : ∀ i∈G',∀ j∈G',i≠j→
      coeffForm T E i A*coeffForm T E j D-coeffForm T E j A*coeffForm T E i D≠0 := by
    intro i hi j hj hij he
    exact hD (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hij⟩)
      (LinearMap.mem_ker.mpr he)
  let D' : Module.End K (S→K) := L.symm.toLinearMap.comp D.val.mulVecLin
  have hSnon : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  letI : Inhabited S := ⟨Classical.choice hSnon⟩
  letI : Nontrivial (S→K) := Pi.nontrivial
  obtain ⟨μ,hμ⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K D'
  have hev : D'.HasEigenvalue μ := (Module.End.hasEigenvalue_iff_mem_spectrum).mpr hμ
  obtain ⟨v,hv⟩ := hev.exists_hasEigenvector
  have hv0 : v≠0 := hv.2
  have hv1 : D' v=μ • v := Module.End.mem_eigenspace_iff.mp hv.1
  have he : D.val.mulVecLin v=μ • A.val.mulVecLin v := by
    have hh := congrArg L hv1
    change L (L.symm (D.val.mulVecLin v)) = L (μ • v) at hh
    rw [LinearEquiv.apply_symm_apply,map_smul] at hh
    exact hh
  let Z : E := D-μ • A
  have hZker : Z.val.mulVecLin.ker≠⊥ := by
    intro hbot
    have hm : v∈Z.val.mulVecLin.ker := by
      apply LinearMap.mem_ker.mpr
      change (D.val-μ • A.val).mulVec v=0
      rw [Matrix.sub_mulVec,Matrix.smul_mulVec]
      exact sub_eq_zero.mpr he
    rw [hbot,Submodule.mem_bot] at hm
    exact hv0 hm
  have hZnull : 0<Module.finrank K Z.val.mulVecLin.ker := by
    by_contra h0
    exact hZker (Submodule.finrank_eq_zero.mp (by omega))
  have hZrank := LinearMap.finrank_range_add_finrank_ker Z.val.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card,hs] at hZrank
  have hZsub := activeSlice_subset G' hG' Z.property
  have hmiss : (G' \ activeSlice T Z.val).card≤1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hij
    obtain ⟨hiG,hi0⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hjG,hj0⟩ := Finset.mem_sdiff.mp hj
    have hiZ : coeffForm T E i Z=0 := by
      by_contra hz
      exact hi0 (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hz⟩)
    have hjZ : coeffForm T E j Z=0 := by
      by_contra hz
      exact hj0 (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hz⟩)
    have hiD : coeffForm T E i D=μ*coeffForm T E i A := by
      simpa [Z,map_sub,map_smul,smul_eq_mul,sub_eq_zero] using hiZ
    have hjD : coeffForm T E j D=μ*coeffForm T E j A := by
      simpa [Z,map_sub,map_smul,smul_eq_mul,sub_eq_zero] using hjZ
    apply hcross i hiG j hjG hij
    rw [hiD,hjD]
    ring
  rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hZsub] at hmiss
  have hZ := native_test_active_loss h G' E hG' Z.val Z.property
  rw [hq,hc,hr] at hZ
  have hsingle : (G' \ activeSlice T Z.val).card=1 := by
    rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hZsub]
    omega
  obtain ⟨i,hi,hact⟩ := single_missing_identity G' (activeSlice T Z.val) hZsub hsingle
  exact four_miss_one_forbidden h hp hq hs G' E hG' h4 h10 hc hr (by omega) Z.val Z.property
    (by omega) i hi (hG'n i hi) hact

private theorem affineRow_ne_zero_capacity (s t x : S → K)
    (hs : dotProduct s x=1) (ht : dotProduct t x=0) (u : K) :
    s+u • t≠0 := by
  intro he
  have hh := congrArg (fun r => dotProduct r x) he
  simp [add_dotProduct,smul_dotProduct,hs,ht] at hh

private theorem rowMoment_capacity (a : P → K) (s t x y : S → K)
    (hx1 : dotProduct s x=1) (hx2 : dotProduct t x=0)
    (hy1 : dotProduct s y=0) (hy2 : dotProduct t y=1) (u : K) :
    (Matrix.vecMulVec a (s+u • t)).mulVecLin x=a ∧
      (Matrix.vecMulVec a (s+u • t)).mulVecLin y=u • a := by
  constructor
  · funext p
    change (∑ s',a p*(s+u • t) s'*x s') = a p
    simp_rw [mul_assoc,← Finset.mul_sum]
    change a p*dotProduct (s+u • t) x=a p
    simp [add_dotProduct,smul_dotProduct,hx1,hx2]
  · funext p
    change (∑ s',a p*(s+u • t) s'*y s') = u*a p
    simp_rw [mul_assoc,← Finset.mul_sum]
    change a p*dotProduct (s+u • t) y=u*a p
    simp [add_dotProduct,smul_dotProduct,hy1,hy2,mul_comm]

/-- Three distinct affine row parameters in a two-dimensional matrix bank
supply a full common-column pencil. -/
private theorem common_column_pencil_capacity
    (F : Submodule K (Matrix P S K)) (hF : Module.finrank K F=2)
    (a b c : P → K) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (s t x y : S → K)
    (hx1 : dotProduct s x=1) (hx2 : dotProduct t x=0)
    (hy1 : dotProduct s y=0) (hy2 : dotProduct t y=1)
    (u v w : K) (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (h1 : Matrix.vecMulVec a (s+u • t)∈F)
    (h2 : Matrix.vecMulVec b (s+v • t)∈F)
    (h3 : Matrix.vecMulVec c (s+w • t)∈F) :
    Matrix.vecMulVec a s∈F ∧ Matrix.vecMulVec a t∈F := by
  let C1 := Matrix.vecMulVec a (s+u • t)
  let C2 := Matrix.vecMulVec b (s+v • t)
  let C3 := Matrix.vecMulVec c (s+w • t)
  obtain ⟨h1x,h1y⟩ := rowMoment_capacity a s t x y hx1 hx2 hy1 hy2 u
  obtain ⟨h2x,h2y⟩ := rowMoment_capacity b s t x y hx1 hx2 hy1 hy2 v
  obtain ⟨h3x,h3y⟩ := rowMoment_capacity c s t x y hx1 hx2 hy1 hy2 w
  have hC1 : C1≠0 := by
    intro he
    apply ha
    rw [← h1x,show Matrix.vecMulVec a (s+u • t)=0 from he]
    simp
  have hnot : C2∉K ∙ C1 := by
    intro hm
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hm
    have hx := congrArg (fun C : Matrix P S K => C.mulVecLin x) hk
    have hy := congrArg (fun C : Matrix P S K => C.mulVecLin y) hk
    change (k • C1).mulVec x=C2.mulVec x at hx
    change (k • C1).mulVec y=C2.mulVec y at hy
    rw [Matrix.smul_mulVec,show C1.mulVec x=a from h1x,show C2.mulVec x=b from h2x] at hx
    rw [Matrix.smul_mulVec,show C1.mulVec y=u • a from h1y,show C2.mulVec y=v • b from h2y] at hy
    obtain ⟨p,hp⟩ := M3Pointcap.exists_nonzero_coord hb
    have hxx := congrFun hx p
    have hyy := congrFun hy p
    change k*a p=b p at hxx
    change k*(u*a p)=v*b p at hyy
    have he : (u-v)*b p=0 := by linear_combination hyy-u*hxx
    exact (mul_ne_zero (sub_ne_zero.mpr huv) hp) he
  have hspan : K ∙ C1 ⊔ K ∙ C2=F := by
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr h1)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr h2))
    rw [Submodule.finrank_sup_span_singleton hnot,finrank_span_singleton hC1,hF]
  have hC3 : C3∈K ∙ C1 ⊔ K ∙ C2 := hspan.symm ▸ h3
  obtain ⟨M,hM,N,hN,hMN⟩ := Submodule.mem_sup.mp hC3
  obtain ⟨α,rfl⟩ := Submodule.mem_span_singleton.mp hM
  obtain ⟨β,rfl⟩ := Submodule.mem_span_singleton.mp hN
  have hx := congrArg (fun C : Matrix P S K => C.mulVecLin x) hMN
  have hy := congrArg (fun C : Matrix P S K => C.mulVecLin y) hMN
  change (α • C1+β • C2).mulVec x=C3.mulVec x at hx
  change (α • C1+β • C2).mulVec y=C3.mulVec y at hy
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
    show C1.mulVec x=a from h1x,show C2.mulVec x=b from h2x,show C3.mulVec x=c from h3x] at hx
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
    show C1.mulVec y=u • a from h1y,show C2.mulVec y=v • b from h2y,show C3.mulVec y=w • c from h3y] at hy
  have hβ : β≠0 := by
    intro hz
    obtain ⟨p,hp⟩ := M3Pointcap.exists_nonzero_coord hc
    have hxx := congrFun hx p
    have hyy := congrFun hy p
    change α*a p+β*b p=c p at hxx
    change α*(u*a p)+β*(v*b p)=w*c p at hyy
    rw [hz,zero_mul,add_zero] at hxx hyy
    have he : (u-w)*c p=0 := by linear_combination hyy-u*hxx
    exact (mul_ne_zero (sub_ne_zero.mpr huw) hp) he
  have hα : α≠0 := by
    intro hz
    obtain ⟨p,hp⟩ := M3Pointcap.exists_nonzero_coord hc
    have hxx := congrFun hx p
    have hyy := congrFun hy p
    change α*a p+β*b p=c p at hxx
    change α*(u*a p)+β*(v*b p)=w*c p at hyy
    rw [hz,zero_mul,zero_add] at hxx hyy
    have he : (v-w)*c p=0 := by linear_combination hyy-v*hxx
    exact (mul_ne_zero (sub_ne_zero.mpr hvw) hp) he
  let k := -(α*(u-w))/(β*(v-w))
  have hk : k≠0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hα (sub_ne_zero.mpr huw)))
    (mul_ne_zero hβ (sub_ne_zero.mpr hvw))
  have hba : b=k • a := by
    funext p
    have hxx := congrFun hx p
    have hyy := congrFun hy p
    change α*a p+β*b p=c p at hxx
    change α*(u*a p)+β*(v*b p)=w*c p at hyy
    change b p=k*a p
    dsimp only [k]
    field_simp [hβ,sub_ne_zero.mpr hvw]
    linear_combination hyy-w*hxx
  have hC2' : Matrix.vecMulVec a (s+v • t)∈F := by
    have hh := F.smul_mem k⁻¹ h2
    change k⁻¹ • Matrix.vecMulVec b (s+v • t)∈F at hh
    rw [hba,Matrix.smul_vecMulVec,smul_smul,inv_mul_cancel₀ hk,one_smul] at hh
    exact hh
  have hct : Matrix.vecMulVec a t∈F := by
    have hh := F.smul_mem (u-v)⁻¹ (F.sub_mem h1 hC2')
    change (u-v)⁻¹ • (Matrix.vecMulVec a (s+u • t)-Matrix.vecMulVec a (s+v • t))∈F at hh
    rw [← Matrix.vecMulVec_sub,show s+u • t-(s+v • t)=(u-v) • t by
      rw [sub_smul]; abel,Matrix.vecMulVec_smul,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr huv),one_smul] at hh
    exact hh
  refine ⟨?_,hct⟩
  have hh := F.sub_mem h1 (F.smul_mem u hct)
  rw [Matrix.vecMulVec_add,Matrix.vecMulVec_smul,add_sub_cancel_right] at hh
  exact hh


theorem native_four_mixed_distinct_impossible {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (G : Finset I) (E : Submodule K (Matrix P S K)) (hE : supported T G E)
    (h4 : Module.finrank K E=4)
    (hc : Module.finrank K (colAggregate E)=3)
    (hr : Module.finrank K (rowAggregate E)=2)
    (h11 : G.card≤11)
    (hn : ∀ i∈G,coeffForm T E i≠0)
    (hnp : ∀ i∈G,∀ j∈G,i≠j→∀ c:K,coeffForm T E j≠c • coeffForm T E i) :
    False := by
  classical
  let G' := G
  have hG' := hE
  have hG'n := hn
  have h10 : G'.card≤11 := h11
  let R := rowAggregate E
  have hR : Module.finrank K R=2 := hr
  have hRn : R≠⊥ := by intro he; rw [he,finrank_bot] at hR; omega
  obtain ⟨t,ht,ht0⟩ := (Submodule.ne_bot_iff _).mp hRn
  obtain ⟨s,hsR,hli,hspan⟩ := pair_basis_of_nonzero R hR t ht ht0
  obtain ⟨x,y,hx1,hx2,hy1,hy2⟩ := dual_pair s t hli
  have hsx : dotProduct s x=1 := by rw [dotProduct_comm]; exact hx1
  have htx : dotProduct t x=0 := by rw [dotProduct_comm]; exact hx2
  have hsy : dotProduct s y=0 := by rw [dotProduct_comm]; exact hy1
  have hty : dotProduct t y=1 := by rw [dotProduct_comm]; exact hy2
  have htests (u : K) : ∃ a : P→K,a≠0 ∧ Matrix.vecMulVec a (s+u • t)∈E :=
    rankOne_test_exists E R (test_le_rowOnlyBank E) h4 hp hR _
      (R.add_mem hsR (R.smul_mem u ht)) (affineRow_ne_zero_capacity s t x hsx htx u)
  choose a ha0 haE using htests
  let C (u : K) := Matrix.vecMulVec (a u) (s+u • t)
  have hmiss (u : K) : 1 < (G' \ activeSlice T (C u)).card := by
    have hh := native_test_active_loss h G' E hG' (C u) (haE u)
    rw [hq,hc,hr] at hh
    have hR1 := outer_rank_le_one (a u) (s+u • t)
    change Module.finrank K (C u).mulVecLin.range≤1 at hR1
    have hsub := activeSlice_subset G' hG' (haE u)
    have hh' : 15≤G'.card+(G'.card-(activeSlice T (C u)).card)+3*Module.finrank K (C u).mulVecLin.range := hh
    have hcard : (G' \ activeSlice T (C u)).card=G'.card-(activeSlice T (C u)).card := by rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hsub]
    by_contra hbad
    have hsingle : (G' \ activeSlice T (C u)).card=1 := by omega
    obtain ⟨i,hi,hact⟩ := single_missing_identity G' (activeSlice T (C u)) hsub hsingle
    exact four_miss_one_forbidden h hp hq hs G' E hG' h4 h10 hc hr (by omega) (C u) (haE u)
      (by omega) i hi (hG'n i hi) hact
  have hpairs : ∀ u : K,∃ i∈G' \ activeSlice T (C u),∃ j∈G' \ activeSlice T (C u),i≠j :=
    fun u => Finset.one_lt_card.mp (hmiss u)
  choose i hi j hj hij using hpairs
  let lab (u : K) := (i u,j u)
  obtain ⟨z,hz⟩ := Finite.exists_infinite_fiber lab
  have hInf : (lab ⁻¹' {z}).Infinite := Set.infinite_coe_iff.mp hz
  obtain ⟨u,hu,_⟩ := hInf.exists_notMem_finset (∅ : Finset K)
  obtain ⟨v,hv,hvu⟩ := hInf.exists_notMem_finset ({u} : Finset K)
  obtain ⟨w,hw,hwu⟩ := hInf.exists_notMem_finset ({u,v} : Finset K)
  have huv : u≠v := fun he => hvu (by simp [← he])
  have huw : u≠w := fun he => hwu (by simp [← he])
  have hvw : v≠w := fun he => hwu (by simp [← he])
  have hu' : lab u=z := hu
  have hv' : lab v=z := hv
  have hw' : lab w=z := hw
  have hiG : i u∈G' := (Finset.mem_sdiff.mp (hi u)).1
  have hjG : j u∈G' := (Finset.mem_sdiff.mp (hj u)).1
  let f := coeffForm T E (i u)
  let g := coeffForm T E (j u)
  let F := (f.prod g).ker.map E.subtype
  have hF : Module.finrank K F=2 := by
    have hh := pairKernel_finrank f g (hG'n _ hiG)
      (hnp _ hiG _ hjG (hij u)) h4
    have hm := (Submodule.equivMapOfInjective E.subtype Subtype.val_injective (f.prod g).ker).finrank_eq
    exact hm.symm.trans hh
  have hmem (l : K) (hl : lab l=z) : C l∈F := by
    have hpair : lab l=lab u := hl.trans hu'.symm
    have hil : i l=i u := congrArg Prod.fst hpair
    have hjl : j l=j u := congrArg Prod.snd hpair
    refine Submodule.mem_map.mpr ⟨⟨C l,haE l⟩,?_,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Prod.ext
    · change T.gamma (C l) (i u)=0
      by_contra he
      exact (Finset.mem_sdiff.mp (hi l)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hil.symm ▸ he⟩)
    · change T.gamma (C l) (j u)=0
      by_contra he
      exact (Finset.mem_sdiff.mp (hj l)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjl.symm ▸ he⟩)
  have hpts := common_column_pencil_capacity F hF (a u) (a v) (a w)
    (ha0 u) (ha0 v) (ha0 w) s t x y hsx htx hsy hty u v w huv huw hvw
    (hmem u hu') (hmem v hv') (hmem w hw')
  have hFE : F≤E := by
    rintro C ⟨a,ha,rfl⟩
    exact a.property
  let E0 := R.map (fixedColLin (a u))
  have hE0 : E0≤E := by
    rintro M ⟨r,hr,rfl⟩
    have he := span_pair_coords s t x y r hx1 hx2 hy1 hy2 (hspan ▸ hr)
    change Matrix.vecMulVec (a u) r∈E
    rw [he,Matrix.vecMulVec_add,Matrix.vecMulVec_smul,Matrix.vecMulVec_smul]
    exact E.add_mem (E.smul_mem _ (hFE hpts.1)) (E.smul_mem _ (hFE hpts.2))
  let G0 := supportUnion T G' E0
  have hG0 := supportUnion_supported G' E0 (fun C hC => hG' C (hE0 hC))
  have hG0n := supportUnion_form_nonzero T G' E0
  obtain ⟨M,hM⟩ := generic_coeff_nonzero T G0 E0 hG0n
  have hact : activeSlice T M.val=G0 := by
    apply Finset.Subset.antisymm (activeSlice_subset G0 hG0 M.property)
    intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hM l hl⟩
  have hMrank : Module.finrank K M.val.mulVecLin.range≤1 := by
    obtain ⟨r,_,he⟩ := Submodule.mem_map.mp M.property
    rw [← he]
    exact outer_rank_le_one (a u) r
  have hrAgg := Submodule.finrank_mono (fixedCol_rowAggregate (a u) (ha0 u) R)
  change Module.finrank K R≤Module.finrank K (rowAggregate E0) at hrAgg
  have hV := row_mass_to_V h G0 E0 hG0
  rw [hq] at hV
  have hU := col_mass_to_U h G' E hG'
  rw [hq,hc] at hU
  have hloss := labelSpan_rank_loss (K := K) T.U G' G0 (supportUnion_subset T G' E0)
  change Module.finrank K (activeU T G')≤Module.finrank K (activeU T G0)+(G'.card-G0.card) at hloss
  have hSyl := native_slice_sylvester h M.val
  dsimp only at hSyl
  rw [hact,hq] at hSyl
  have hcard := Finset.card_le_card (supportUnion_subset T G' E0)
  change G0.card≤G'.card at hcard
  omega


#print axioms native_four_full_distinct_impossible
#print axioms native_four_mixed_distinct_impossible
end M3Native
