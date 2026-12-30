import NativeThree
/-! Three-dimensional native lower bound for a tape exact only on a test
subspace. This reuses the exact pointwise geometry from D's immutable
NativeThree package, with only the cycle-CB contraction required. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

/-- No equality outside the indicated physical third tests is required. -/
def nativeCBExact (T : MatrixTape K P Q S I) (C : Matrix P S K) : Prop :=
  ∀ B : Matrix S Q K,(∑ i,(T.beta B i*T.gamma C i) • T.U i)=C*B

def nativeThirdExact (T : MatrixTape K P Q S I)
    (E : Submodule K (Matrix P S K)) : Prop :=
  ∀ C∈E,nativeCBExact T C

theorem nativeThirdExact_of_exact {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (E : Submodule K (Matrix P S K)) : nativeThirdExact T E :=
  fun C _ B=>h.mul_cycleCB C B

theorem nativeKoszul_sum_partial {T : MatrixTape K P Q S I} (C1 C2 C3 : Matrix P S K)
    (h1 : nativeCBExact T C1) (h2 : nativeCBExact T C2) (h3 : nativeCBExact T C3) :
    (∑ i, koszulTerm T C1 C2 C3 i) = nativeKoszul (Q := Q) C1 C2 C3 := by
  apply LinearMap.ext
  intro B
  simp only [LinearMap.sum_apply]
  apply Prod.ext
  · rw [Prod.fst_sum]
    change (∑ i, (-T.gamma C3 i*T.beta B.2.1 i+T.gamma C2 i*T.beta B.2.2 i) • T.U i) =
      -C3*B.2.1+C2*B.2.2
    simp_rw [add_smul,neg_mul,neg_smul,Finset.sum_add_distrib,Finset.sum_neg_distrib,
      mul_comm (T.gamma C3 _),mul_comm (T.gamma C2 _)]
    rw [h3,h2,Matrix.neg_mul]
  · rw [Prod.snd_sum]
    apply Prod.ext
    · rw [Prod.fst_sum]
      change (∑ i, (T.gamma C3 i*T.beta B.1 i-T.gamma C1 i*T.beta B.2.2 i) • T.U i) =
        C3*B.1-C1*B.2.2
      simp_rw [sub_smul,Finset.sum_sub_distrib,mul_comm (T.gamma C3 _),mul_comm (T.gamma C1 _)]
      rw [h3,h1]
    · rw [Prod.snd_sum]
      change (∑ i, (-T.gamma C2 i*T.beta B.1 i+T.gamma C1 i*T.beta B.2.1 i) • T.U i) =
        -C2*B.1+C1*B.2.1
      simp_rw [add_smul,neg_mul,neg_smul,Finset.sum_add_distrib,Finset.sum_neg_distrib,
        mul_comm (T.gamma C2 _),mul_comm (T.gamma C1 _)]
      rw [h2,h1,Matrix.neg_mul]

theorem nativeKoszul_rank_upper_partial {T : MatrixTape K P Q S I} (G : Finset I) (C1 C2 C3 : Matrix P S K)
    (h1 : nativeCBExact T C1) (h2 : nativeCBExact T C2) (h3 : nativeCBExact T C3)
    (hz : ∀ i ∉ G, T.gamma C1 i=0 ∧ T.gamma C2 i=0 ∧ T.gamma C3 i=0) :
    Module.finrank K (nativeKoszul (Q := Q) C1 C2 C3).range ≤ 2*G.card := by
  classical
  have he : (∑ i ∈ G,koszulTerm T C1 C2 C3 i) = nativeKoszul (Q := Q) C1 C2 C3 := by
    rw [← nativeKoszul_sum_partial C1 C2 C3 h1 h2 h3]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hnot
    obtain ⟨h1,h2,h3⟩ := hz i hnot
    apply LinearMap.ext
    intro B
    change ((-T.gamma C3 i*T.beta B.2.1 i+T.gamma C2 i*T.beta B.2.2 i) • T.U i,
      (T.gamma C3 i*T.beta B.1 i-T.gamma C1 i*T.beta B.2.2 i) • T.U i,
      (-T.gamma C2 i*T.beta B.1 i+T.gamma C1 i*T.beta B.2.1 i) • T.U i) = _
    simp [h1,h2,h3]
  rw [← he]
  exact le_trans (rank_sum_le G _) (by
    calc
      _ ≤ ∑ i ∈ G,2 := Finset.sum_le_sum (fun i hi => koszulTerm_rank T C1 C2 C3 i)
      _ = _ := by simp [mul_comm])

theorem symmetric_test_support_partial {T : MatrixTape K P Q S I} (G : Finset I) (a b ap bp : P → K) (s t x y : S → K)
    (hpa : dotProduct ap a=1) (hpb : dotProduct ap b=0)
    (hqa : dotProduct bp a=0) (hqb : dotProduct bp b=1)
    (hsx : dotProduct s x=1) (hsy : dotProduct s y=0)
    (htx : dotProduct t x=0) (hty : dotProduct t y=1)
    (h1 : nativeCBExact T (Matrix.vecMulVec a s))
    (h2 : nativeCBExact T (Matrix.vecMulVec a t+Matrix.vecMulVec b s))
    (h3 : nativeCBExact T (Matrix.vecMulVec b t))
    (hz : ∀ i ∉ G, T.gamma (Matrix.vecMulVec a s) i=0 ∧
      T.gamma (Matrix.vecMulVec a t+Matrix.vecMulVec b s) i=0 ∧
      T.gamma (Matrix.vecMulVec b t) i=0) : 3*Fintype.card Q ≤ G.card := by
  have hl := symmetric_native_rank (Q := Q) a b ap bp s t x y hpa hpb hqa hqb hsx hsy htx hty
  have hu := nativeKoszul_rank_upper_partial G _ _ _ h1 h2 h3 hz
  omega

theorem native_mul_sum_support_partial {T : MatrixTape K P Q S I} (C : Matrix P S K) (h : nativeCBExact T C) (B : Matrix S Q K) (G : Finset I)
    (hz : ∀ i ∉ G,T.gamma C i=0) :
    (∑ i ∈ G,(T.beta B i*T.gamma C i) • T.U i) = C*B := by
  rw [← h B]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i hi hnot
  simp [hz i hnot]

/-- Every projected physical row in a rank-one test with nonzero projection
lies in the span of the corresponding projected active literal U labels. -/
theorem row_pivot_span_partial {T : MatrixTape K P Q S I} (G : Finset I) (b bp : P → K) (s x : S → K)
    (hb : dotProduct bp b=1) (hs : dotProduct s x=1)
    (h : nativeCBExact T (Matrix.vecMulVec b s))
    (hz : ∀ i ∉ G, T.gamma (Matrix.vecMulVec b s) i=0) :
    Submodule.span K (Set.range fun i : {i // i ∈ G} => rowApply bp (T.U i)) = ⊤ := by
  classical
  apply top_unique
  intro r hr
  let B := Matrix.vecMulVec x r
  have he := native_mul_sum_support_partial (Matrix.vecMulVec b s) h B G hz
  have hf : rowApply bp (Matrix.vecMulVec b s * B) = r := by
    simp [B,Matrix.vecMulVec_mul_vecMulVec,hs,rowApply_outer,hb]
  have hsum := congrArg (rowApply bp) he
  rw [hf,map_sum] at hsum
  rw [← hsum]
  simp_rw [map_smul]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)

/-- Exact top-row slice identity after deleting independent projected U
pivots: all remaining V coefficient annihilation implies native zero. -/
theorem kernel_after_row_pivots_partial [DecidableEq I] {T : MatrixTape K P Q S I} (G J : Finset I) (hJ : J ⊆ G)
    (bp : P → K) (hli : LinearIndependent K (fun i : {i // i ∈ J} => rowApply bp (T.U i)))
    (C : Matrix P S K) (h : nativeCBExact T C) (hC : ∀ i ∉ G,T.gamma C i=0)
    (B : Matrix S Q K) (hB : betaRestrict T (G \ J) B=0)
    (hproj : rowApply bp (C*B)=0) : C*B=0 := by
  classical
  have hsum : (∑ i ∈ J,(T.beta B i*T.gamma C i) • T.U i) = C*B := by
    rw [← native_mul_sum_support_partial C h B G hC]
    apply Finset.sum_subset hJ
    intro i hi hnot
    have he : T.beta B i = 0 := congrFun hB ⟨i,Finset.mem_sdiff.mpr ⟨hi,hnot⟩⟩
    simp [he]
  have hzero := congrArg (rowApply bp) hsum
  rw [hproj,map_sum] at hzero
  simp_rw [map_smul] at hzero
  have hzero' : (∑ i : {i // i∈J}, (T.beta B i*T.gamma C i) • rowApply bp (T.U i)) = 0 := by
    exact (Finset.sum_subtype J (fun _ => Iff.rfl) (fun i : I => (T.beta B i*T.gamma C i) • rowApply bp (T.U i))).symm.trans hzero
  have hc := Fintype.linearIndependent_iff.mp hli _ hzero'
  rw [← hsum]
  apply Finset.sum_eq_zero
  intro i hi
  have he := hc ⟨i,hi⟩
  simp [he]

theorem degenerate_test_support_partial {T : MatrixTape K P Q S I} (G : Finset I) (a b ap bp : P → K) (s t x y : S → K)
    (hpa : dotProduct ap a=1) (hqa : dotProduct bp a=0) (hqb : dotProduct bp b=1)
    (hsx : dotProduct s x=1) (hsy : dotProduct s y=0)
    (htx : dotProduct t x=0) (hty : dotProduct t y=1)
    (h1 : nativeCBExact T (Matrix.vecMulVec a s))
    (h2 : nativeCBExact T (Matrix.vecMulVec a t))
    (h3 : nativeCBExact T (Matrix.vecMulVec b s))
    (hz : ∀ i ∉ G,T.gamma (Matrix.vecMulVec a s) i=0 ∧
      T.gamma (Matrix.vecMulVec a t) i=0 ∧ T.gamma (Matrix.vecMulVec b s) i=0) :
    3*Fintype.card Q ≤ G.card := by
  classical
  obtain ⟨J,hJ,hli,hcard⟩ := finset_span_basis (K := K) G (fun i => rowApply bp (T.U i))
  rw [row_pivot_span_partial G b bp s x hqb hsx h3 (fun i hi => (hz i hi).2.2),
    finrank_top,Module.finrank_fintype_fun_eq_card] at hcard
  have hker : (betaRestrict T (G \ J)).ker ≤ (rowApplyPair (Q := Q) s t).ker := by
    intro B hB
    have hB' := LinearMap.mem_ker.mp hB
    have hp (r : S → K) : rowApply bp (Matrix.vecMulVec a r * B)=0 := by
      rw [Matrix.vecMulVec_mul,rowApply_outer,hqa,zero_smul]
    have h1 := kernel_after_row_pivots_partial G J hJ bp hli (Matrix.vecMulVec a s) h1
      (fun i hi => (hz i hi).1) B hB' (hp s)
    have h2 := kernel_after_row_pivots_partial G J hJ bp hli (Matrix.vecMulVec a t) h2
      (fun i hi => (hz i hi).2.1) B hB' (hp t)
    have hs0 : rowApply s B=0 := by
      have hh := congrArg (rowApply ap) h1
      rw [Matrix.vecMulVec_mul,rowApply_outer,hpa,one_smul] at hh
      simpa only [rowApply,LinearMap.coe_mk,AddHom.coe_mk,Matrix.vecMul_zero] using hh
    have ht0 : rowApply t B=0 := by
      have hh := congrArg (rowApply ap) h2
      rw [Matrix.vecMulVec_mul,rowApply_outer,hpa,one_smul] at hh
      simpa only [rowApply,LinearMap.coe_mk,AddHom.coe_mk,Matrix.vecMul_zero] using hh
    exact LinearMap.mem_ker.mpr (Prod.ext hs0 ht0)
  have hkd := Submodule.finrank_mono hker
  have hr1 := LinearMap.finrank_range_add_finrank_ker (betaRestrict T (G \ J))
  have hr2 := LinearMap.finrank_range_add_finrank_ker (rowApplyPair (Q := Q) s t)
  rw [LinearMap.range_eq_top.mpr (rowApplyPair_surjective s t x y hsx hsy htx hty),
    finrank_top,Module.finrank_prod,Module.finrank_fintype_fun_eq_card] at hr2
  have hr3 := Submodule.finrank_le (betaRestrict T (G \ J)).range
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,Finset.card_sdiff,Finset.inter_eq_left.mpr hJ] at hr3
  have hle := Finset.card_le_card hJ
  omega

private theorem outer_normal_nonzero_partial
    (H : Submodule K (P → K)) (R : Submodule K (S → K))
    (hH : Module.finrank K H=2)
    (C : Matrix P S K) (hC : C∈doubleBank H R)
    (f : Matrix P S K →ₗ[K] K) (hf : f C≠0) :
    ∃ b∈H, ∃ t∈R, f (Matrix.vecMulVec b t)≠0 := by
  have hn : H≠⊥ := by
    intro he
    rw [he,finrank_bot] at hH
    omega
  obtain ⟨b,hb,hb0⟩ := (Submodule.ne_bot_iff _).mp hn
  obtain ⟨a,ha,hli,hspan⟩ := pair_basis_of_nonzero H hH b hb hb0
  obtain ⟨x,y,hx1,hx2,hy1,hy2⟩ := dual_pair a b hli
  have he := doubleBank_decomp H R a b x y hspan hx1 hx2 hy1 hy2 C hC
  by_cases h0 : f (Matrix.vecMulVec a (rowApply x C)) = 0
  · refine ⟨b,hb,rowApply y C,rowApply_mem_rowBank H R C hC y,?_⟩
    intro h1
    apply hf
    rw [he,map_add,h0,h1,add_zero]
  · exact ⟨a,ha,rowApply x C,rowApply_mem_rowBank H R C hC x,h0⟩

theorem native_three_in_doubleBank_partial {T : MatrixTape K P Q S I} (G : Finset I) (E : Submodule K (Matrix P S K)) (h : nativeThirdExact T E) (hE : supported T G E)
    (h3 : Module.finrank K E=3)
    (H : Submodule K (P → K)) (R : Submodule K (S → K))
    (hH : Module.finrank K H=2) (hR : Module.finrank K R=2)
    (hEL : E ≤ doubleBank H R) :
    3*Fintype.card Q ≤ G.card := by
  let L := doubleBank H R
  have hdL : Module.finrank K L=4 := by
    change Module.finrank K (doubleBank H R)=4
    rw [doubleBank_finrank_two_left H R hH]
    rw [hR]
  have hlt : E < L := lt_of_le_of_ne hEL (fun he => by rw [he,hdL] at h3; omega)
  obtain ⟨C,hCL,hCE⟩ := exists_mem_notMem_of_lt hlt
  obtain ⟨f,hf,hEf⟩ := Submodule.exists_le_ker_of_notMem hCE
  have hLker : L ⊓ f.ker < L := by
    apply lt_of_le_of_ne inf_le_left
    intro he
    have hh : C∈L⊓f.ker := he.symm ▸ hCL
    exact hf (LinearMap.mem_ker.mp hh.2)
  have heq : L ⊓ f.ker = E := by
    symm
    apply Submodule.eq_of_le_of_finrank_le (show E≤L⊓f.ker from le_inf hEL hEf)
    have hh := Submodule.finrank_lt_finrank_of_lt hLker
    omega
  have memE (M : Matrix P S K) (hM : M∈L) (hm : f M=0) : M∈E :=
    heq ▸ (show M∈L⊓f.ker from ⟨hM,LinearMap.mem_ker.mpr hm⟩)
  obtain ⟨b,hb,t,ht,hbt⟩ := outer_normal_nonzero_partial H R hH C hCL f hf
  have hb0 : b≠0 := by intro he; exact hbt (by simp [he])
  have ht0 : t≠0 := by intro he; exact hbt (by simp [he])
  obtain ⟨a0,ha0,haind,_⟩ := pair_basis_of_nonzero H hH b hb hb0
  obtain ⟨s0,hs0,hsind,_⟩ := pair_basis_of_nonzero R hR t ht ht0
  obtain ⟨ap,bp0,hp1,hp2,hp3,hp4⟩ := dual_pair a0 b haind
  obtain ⟨x,y0,hx1,hx2,hx3,hx4⟩ := dual_pair s0 t hsind
  let c := f (Matrix.vecMulVec a0 t)/f (Matrix.vecMulVec b t)
  let d := f (Matrix.vecMulVec b s0)/f (Matrix.vecMulVec b t)
  let a := a0-c • b
  let s := s0-d • t
  let bp := bp0+c • ap
  let y := y0+d • x
  have ha : a∈H := H.sub_mem ha0 (H.smul_mem c hb)
  have hs : s∈R := R.sub_mem hs0 (R.smul_mem d ht)
  have hpa : dotProduct ap a=1 := by
    simp [a,dotProduct_sub,dotProduct_smul,hp1,hp2]
  have hpb : dotProduct ap b=0 := hp2
  have hqa : dotProduct bp a=0 := by
    simp [bp,a,add_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_smul,
      hp1,hp2,hp3,hp4,smul_eq_mul]
  have hqb : dotProduct bp b=1 := by
    simp [bp,add_dotProduct,smul_dotProduct,hp2,hp4]
  have hsx : dotProduct s x=1 := by
    rw [dotProduct_comm]
    simp [s,dotProduct_sub,dotProduct_smul,hx1,hx2]
  have hsy : dotProduct s y=0 := by
    rw [dotProduct_comm]
    simp [y,s,add_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_smul,
      hx1,hx2,hx3,hx4,smul_eq_mul]
  have htx : dotProduct t x=0 := by simpa [dotProduct_comm] using hx2
  have hty : dotProduct t y=1 := by
    rw [dotProduct_comm]
    simp [y,add_dotProduct,smul_dotProduct,hx2,hx4]
  have hat : f (Matrix.vecMulVec a t)=0 := by
    rw [show a=a0-c • b from rfl,Matrix.sub_vecMulVec,Matrix.smul_vecMulVec,map_sub,map_smul]
    change f (Matrix.vecMulVec a0 t) - c*f (Matrix.vecMulVec b t)=0
    simp [c,hbt]
  have hbs : f (Matrix.vecMulVec b s)=0 := by
    rw [show s=s0-d • t from rfl,Matrix.vecMulVec_sub,Matrix.vecMulVec_smul,map_sub,map_smul]
    change f (Matrix.vecMulVec b s0) - d*f (Matrix.vecMulVec b t)=0
    simp [d,hbt]
  have hEat := memE _ (outer_mem_doubleBank ha ht) hat
  have hEbs := memE _ (outer_mem_doubleBank hb hs) hbs
  by_cases has : f (Matrix.vecMulVec a s)=0
  · have hEas := memE _ (outer_mem_doubleBank ha hs) has
    exact degenerate_test_support_partial G a b ap bp s t x y hpa hqa hqb hsx hsy htx hty
      (h _ hEas) (h _ hEat) (h _ hEbs)
      (fun i hi => ⟨hE _ hEas i hi,hE _ hEat i hi,hE _ hEbs i hi⟩)
  · let k := -(f (Matrix.vecMulVec b t))/f (Matrix.vecMulVec a s)
    have hk : k≠0 := div_ne_zero (neg_ne_zero.mpr hbt) has
    let s' := k • s
    let x' := k⁻¹ • x
    have hEbs' := memE _ (outer_mem_doubleBank hb (R.smul_mem k hs)) (by
      rw [Matrix.vecMulVec_smul,map_smul,hbs,smul_zero])
    have hEcross := memE _
      (L.add_mem (outer_mem_doubleBank ha (R.smul_mem k hs)) (outer_mem_doubleBank hb ht))
      (by
        rw [map_add,Matrix.vecMulVec_smul,map_smul]
        change k*f (Matrix.vecMulVec a s)+f (Matrix.vecMulVec b t)=0
        simp [k,has])
    have hts' : dotProduct t x'=0 := by simp [x',dotProduct_smul,htx]
    have hss' : dotProduct s' x'=1 := by
      simp [s',x',smul_dotProduct,dotProduct_smul,smul_eq_mul,hsx,hk]
    have hsy' : dotProduct s' y=0 := by simp [s',smul_dotProduct,hsy]
    exact symmetric_test_support_partial G a b ap bp t s' y x' hpa hpb hqa hqb hty hts' hsy' hss'
      (h _ hEat) (h _ hEcross) (h _ hEbs')
      (fun i hi => ⟨hE _ hEat i hi,hE _ hEcross i hi,hE _ hEbs' i hi⟩)


#print axioms native_three_in_doubleBank_partial
end M3Native
