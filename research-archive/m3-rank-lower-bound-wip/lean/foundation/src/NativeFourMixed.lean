import NativeFourFull
import Mathlib.Data.Fintype.Pigeonhole
/-! Mixed 3-by-2 aggregate case of native f4≥11. The finite union of
two-form kernels is handled by an infinite fiber and an elementary
two-moment calculation, with no algebraic-geometry theorem. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

def rowOnlyBank (R : Submodule K (S → K)) :
    Submodule K (Matrix P S K) :=
  (columnBank (Q := P) R).comap (Matrix.transposeLinearEquiv P S K K).toLinearMap

theorem rowOnlyBank_finrank (R : Submodule K (S → K)) :
    Module.finrank K (rowOnlyBank (P := P) R)=Fintype.card P*Module.finrank K R := by
  let tr := Matrix.transposeLinearEquiv P S K K
  have he := (Submodule.equivMapOfInjective tr.toLinearMap tr.injective (rowOnlyBank (P := P) R)).finrank_eq
  have hmap : (rowOnlyBank (P := P) R).map tr.toLinearMap=columnBank (Q := P) R :=
    Submodule.map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr tr.surjective]; exact le_top)
  rw [hmap,columnBank_finrank] at he
  exact he

theorem test_le_rowOnlyBank (E : Submodule K (Matrix P S K)) :
    E≤rowOnlyBank (rowAggregate E) :=
  fun C hC => (test_le_doubleBank E hC).2

theorem outerRightLin_injective (r : S → K) (hr : r≠0) :
    Function.Injective (outerRightLin (P := P) r) := by
  obtain ⟨s,hs⟩ := M3Pointcap.exists_nonzero_coord hr
  intro a b he
  funext p
  have hh : a p*r s=b p*r s := congrFun (congrFun he p) s
  exact mul_right_cancel₀ hs hh

theorem rankOne_test_exists (E : Submodule K (Matrix P S K))
    (R : Submodule K (S → K)) (hER : E≤rowOnlyBank R)
    (h4 : Module.finrank K E=4) (hp : Fintype.card P=3)
    (hR : Module.finrank K R=2)
    (r : S → K) (hr : r∈R) (hr0 : r≠0) :
    ∃ a : P → K,a≠0 ∧ Matrix.vecMulVec a r∈E := by
  let H := (outerRightLin (P := P) r).range
  have hH : H≤rowOnlyBank R := by
    rintro M ⟨a,rfl⟩ p
    exact R.smul_mem (a p) hr
  have hdH : Module.finrank K H=3 := by
    have hh := (LinearEquiv.ofInjective _ (outerRightLin_injective (P := P) r hr0)).finrank_eq
    change Module.finrank K (P→K)=Module.finrank K H at hh
    rw [Module.finrank_fintype_fun_eq_card,hp] at hh
    exact hh.symm
  have hsup := Submodule.finrank_mono (sup_le hER hH)
  rw [rowOnlyBank_finrank,hp,hR] at hsup
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq E H
  have hnon : E⊓H≠⊥ := by
    intro he
    rw [he,finrank_bot] at hdim
    omega
  obtain ⟨M,hm,hm0⟩ := (Submodule.ne_bot_iff _).mp hnon
  obtain ⟨a,he⟩ := hm.2
  refine ⟨a,?_,?_⟩
  · intro ha
    apply hm0
    rw [← he,ha,map_zero]
  · change (outerRightLin r) a∈E
    rw [he]
    exact hm.1

theorem outer_rank_le_one (a : P → K) (r : S → K) :
    Module.finrank K (Matrix.vecMulVec a r).mulVecLin.range≤1 := by
  have hle : (Matrix.vecMulVec a r).mulVecLin.range≤K ∙ a := by
    rintro v ⟨w,rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨dotProduct r w,?_⟩
    funext p
    change dotProduct r w*a p=∑ s,a p*r s*w s
    rw [dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s hs
    ring
  apply le_trans (Submodule.finrank_mono hle)
  by_cases he : a=0
  · rw [he,Submodule.span_zero_singleton,finrank_bot]; omega
  · rw [finrank_span_singleton he]

theorem pairForm_surjective {X : Type*} [AddCommGroup X] [Module K X]
    (f g : X →ₗ[K] K) (hf : f≠0) (hfg : ∀ c : K,g≠c • f) :
    Function.Surjective (f.prod g) := by
  obtain ⟨u,hu⟩ := nonzeroForm_surjective f hf 1
  have hu0 : f u≠0 := by simp [hu]
  obtain ⟨z,hz⟩ := nonzeroForm_surjective (pencilForm f g u)
    (pencilForm_nonzero f g u hu0 hfg) 1
  let v := z-f z • u
  have hvf : f v=0 := by simp [v,hu]
  have hvg : g v=1 := by
    change f u*g z-g u*f z=1 at hz
    simp only [hu,one_mul] at hz
    simpa [v,map_sub,map_smul,smul_eq_mul,mul_comm] using hz
  intro y
  refine ⟨y.1 • u + (y.2-y.1*g u) • v,?_⟩
  apply Prod.ext
  · change f _=y.1
    simp [map_add,map_smul,hu,hvf]
  · change g _=y.2
    simp [map_add,map_smul,hvg,smul_eq_mul]

theorem pairKernel_finrank {X : Type*} [AddCommGroup X] [Module K X] [Module.Finite K X]
    (f g : X →ₗ[K] K) (hf : f≠0) (hfg : ∀ c : K,g≠c • f)
    (hd : Module.finrank K X=4) :
    Module.finrank K (f.prod g).ker=2 := by
  have hh := LinearMap.finrank_range_add_finrank_ker (f.prod g)
  rw [LinearMap.range_eq_top.mpr (pairForm_surjective f g hf hfg),finrank_top,
    Module.finrank_prod,Module.finrank_self,hd] at hh
  omega

private theorem affineRow_ne_zero (s t x : S → K)
    (hs : dotProduct s x=1) (ht : dotProduct t x=0) (u : K) :
    s+u • t≠0 := by
  intro he
  have hh := congrArg (fun r => dotProduct r x) he
  simp [add_dotProduct,smul_dotProduct,hs,ht] at hh

private theorem rowMoment (a : P → K) (s t x y : S → K)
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
private theorem common_column_pencil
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
  obtain ⟨h1x,h1y⟩ := rowMoment a s t x y hx1 hx2 hy1 hy2 u
  obtain ⟨h2x,h2y⟩ := rowMoment b s t x y hx1 hx2 hy1 hy2 v
  obtain ⟨h3x,h3y⟩ := rowMoment c s t x y hx1 hx2 hy1 hy2 w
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


def fixedColLin (a : P → K) : (S → K) →ₗ[K] Matrix P S K where
  toFun := Matrix.vecMulVec a
  map_add' x y := Matrix.vecMulVec_add a x y
  map_smul' t x := Matrix.vecMulVec_smul t a x

theorem fixedCol_rowAggregate (a : P → K) (ha : a≠0) (R : Submodule K (S → K)) :
    R≤rowAggregate (R.map (fixedColLin a)) := by
  obtain ⟨p,hp⟩ := M3Pointcap.exists_nonzero_coord ha
  intro r hr
  have hh : (a p) • r∈rowAggregate (R.map (fixedColLin a)) := by
    apply Submodule.subset_span
    refine ⟨(Matrix.vecMulVec a r).transpose,?_,p,rfl⟩
    exact Submodule.mem_map.mpr ⟨_,Submodule.mem_map.mpr ⟨r,hr,rfl⟩,rfl⟩
  have hm := (rowAggregate (R.map (fixedColLin a))).smul_mem (a p)⁻¹ hh
  simpa [smul_smul,inv_mul_cancel₀ hp] using hm

theorem native_four_mixed_aggregate {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (G : Finset I) (E : Submodule K (Matrix P S K)) (hE : supported T G E)
    (h4 : Module.finrank K E=4)
    (hc : Module.finrank K (colAggregate E)=3)
    (hr : Module.finrank K (rowAggregate E)=2) :
    11≤G.card := by
  classical
  by_contra hn
  let G' := supportUnion T G E
  have hG' := supportUnion_supported G E hE
  have hG'n := supportUnion_form_nonzero T G E
  have hGc : G'.card≤G.card := Finset.card_le_card (supportUnion_subset T G E)
  have h10 : G'.card≤10 := by omega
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
      (R.add_mem hsR (R.smul_mem u ht)) (affineRow_ne_zero s t x hsx htx u)
  choose a ha0 haE using htests
  let C (u : K) := Matrix.vecMulVec (a u) (s+u • t)
  have hmiss (u : K) : 1 < (G' \ activeSlice T (C u)).card := by
    have hh := native_test_active_loss h G' E hG' (C u) (haE u)
    rw [hq,hc,hr] at hh
    have hR1 := outer_rank_le_one (a u) (s+u • t)
    change Module.finrank K (C u).mulVecLin.range≤1 at hR1
    rw [Finset.card_sdiff,Finset.inter_eq_left.mpr (activeSlice_subset G' hG' (haE u))]
    change 1<G'.card-(activeSlice T (C u)).card
    omega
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
      (four_form_nonproportional h hp hq hs G' E hG' h4 h10 _ _ hiG hjG (hij u) (hG'n _ hiG)) h4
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
  have hpts := common_column_pencil F hF (a u) (a v) (a w)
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

#print axioms rankOne_test_exists
#print axioms pairKernel_finrank
#print axioms common_column_pencil
#print axioms native_four_mixed_aggregate
end M3Native
