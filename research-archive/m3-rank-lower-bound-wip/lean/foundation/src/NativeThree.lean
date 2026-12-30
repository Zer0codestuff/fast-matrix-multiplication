import TwoDimBank
/-! Native three-dimensional test lower bound in the doubly
two-dimensional aggregate case, with the normal's two ranks handled
without a classification or characteristic assumption. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

private theorem outer_normal_nonzero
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

theorem native_three_in_doubleBank {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (E : Submodule K (Matrix P S K)) (hE : supported T G E)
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
  obtain ⟨b,hb,t,ht,hbt⟩ := outer_normal_nonzero H R hH C hCL f hf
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
    exact degenerate_test_support h G a b ap bp s t x y hpa hqa hqb hsx hsy htx hty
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
    exact symmetric_test_support h G a b ap bp t s' y x' hpa hpb hqa hqb hty hts' hsy' hss'
      (fun i hi => ⟨hE _ hEat i hi,hE _ hEcross i hi,hE _ hEbs' i hi⟩)

#print axioms outer_normal_nonzero
#print axioms native_three_in_doubleBank

theorem extend_to_two {X : Type*} [AddCommGroup X] [Module K X] [Module.Finite K X]
    (H : Submodule K X) (hH : Module.finrank K H≤2)
    (hX : 2≤Module.finrank K X) :
    ∃ L≥H, Module.finrank K L=2 := by
  have grow (A : Submodule K X) (ha : Module.finrank K A<2) :
      ∃ B≥A, Module.finrank K B=Module.finrank K A+1 := by
    have hlt : A < ⊤ := by
      apply lt_of_le_of_ne le_top
      intro he
      rw [he,finrank_top] at ha
      omega
    obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_lt hlt
    exact ⟨A ⊔ K ∙ v,le_sup_left,Submodule.finrank_sup_span_singleton hv⟩
  by_cases he : Module.finrank K H=2
  · exact ⟨H,le_rfl,he⟩
  · obtain ⟨A,hA,hdA⟩ := grow H (by omega)
    by_cases heA : Module.finrank K A=2
    · exact ⟨A,hA,heA⟩
    · obtain ⟨B,hB,hdB⟩ := grow A (by omega)
      exact ⟨B,le_trans hA hB,by omega⟩

theorem doubleBank_mono {H H' : Submodule K (P → K)} {R R' : Submodule K (S → K)}
    (hh : H≤H') (hr : R≤R') : doubleBank H R ≤ doubleBank H' R' := by
  intro M hM
  exact ⟨fun q => hh (hM.1 q),fun p => hr (hM.2 p)⟩

/-- Complete native f3≥9 theorem for arbitrary three-dimensional test
spaces of a square physical 3-by-3 output and inner width 3. More generally
the bound is three times the inner width; all characteristic. -/
theorem native_three {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=3) (hs : Fintype.card S=3)
    (G : Finset I) (E : Submodule K (Matrix P S K)) (hE : supported T G E)
    (h3 : Module.finrank K E=3) : 3*Fintype.card Q ≤ G.card := by
  by_cases hc : 3≤Module.finrank K (colAggregate E)
  · have h1 := Nat.mul_le_mul_left (Fintype.card Q) hc
    rw [mul_comm (Fintype.card Q) 3] at h1
    exact le_trans h1 (native_col_mass h G E hE)
  by_cases hr : 3≤Module.finrank K (rowAggregate E)
  · have hm := row_mass_to_V h G E hE
    have hv : Module.finrank K (activeV T G) ≤ G.card := by
      have hh := finrank_range_le_card (R := K) (fun i : {i // i ∈ G} => T.V i)
      rw [Fintype.card_coe] at hh
      exact hh
    have h1 := Nat.mul_le_mul_left (Fintype.card Q) hr
    rw [mul_comm (Fintype.card Q) 3] at h1
    exact le_trans h1 (le_trans hm hv)
  obtain ⟨H,hH1,hH2⟩ := extend_to_two (colAggregate E) (by omega)
    (by rw [Module.finrank_fintype_fun_eq_card,hp]; omega)
  obtain ⟨R,hR1,hR2⟩ := extend_to_two (rowAggregate E) (by omega)
    (by rw [Module.finrank_fintype_fun_eq_card,hs]; omega)
  exact native_three_in_doubleBank h G E hE h3 H R hH2 hR2
    (le_trans (test_le_doubleBank E) (doubleBank_mono hH1 hR1))

#print axioms extend_to_two
#print axioms native_three
end M3Native
