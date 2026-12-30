import NativeFiveRectangular
import NativeTwoOuterDeletion
import RankTwoLinearChart
import NativeCenterGauge
import NativeFiveRegularPair
/-! An isotropic off-diagonal rank-two chart for a five-dimensional native
space yields the strict lower bound. If both aggregate dimensions are
full the two deleted outer banks give the stronger fifteen lower bound. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation
variable {K Q I:Type*} [Field K] [IsAlgClosed K] [Fintype Q] [Fintype I] [Nonempty Q]

def bottomRightLin : Matrix (Fin 3) (Fin 3) K→ₗ[K]K where
  toFun M:=M 2 2
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

theorem native_five_isotropic_chart14 {J:Type*}
    {T:MatrixTape K (Fin 3) Q (Fin 3) I} (h:T.BrentExact) (hq:Fintype.card Q=3)
    (G:Finset I) (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hE:supported T G E)
    (h5:Module.finrank K E=5) (M:J→Matrix (Fin 3) (Fin 3) K)
    (hspan:Submodule.span K (Set.range M)=E)
    (hbot:∀ j,M j 2 2=0) (hQ:∀ j,rankTwoQ (M j)=0)
    (hpair:∀ i j,rankTwoQ (M i+M j)=0) : 14≤G.card := by
  classical
  by_cases hc:Module.finrank K (colAggregate E)≤2
  · exact native_five_colplane14 h (by simp) hq (by simp) G E hE h5 hc
  by_cases hr:Module.finrank K (rowAggregate E)≤2
  · exact native_five_rowplane14 h (by simp) hq (by simp) G E hE h5 hr
  have hc3 : Module.finrank K (colAggregate E)=3 := by
    have hh:=Submodule.finrank_le (colAggregate E)
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  have hr3 : Module.finrank K (rowAggregate E)=3 := by
    have hh:=Submodule.finrank_le (rowAggregate E)
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  have hzero : ∀ C∈E,C 2 2=0 := by
    have hle:E≤(bottomRightLin (K:=K)).ker := by
      rw [← hspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact LinearMap.mem_ker.mpr (hbot j)
    exact fun C hC=>LinearMap.mem_ker.mp (hle hC)
  let L:=rankTwoCrossLin.domRestrict E
  let Z:=L.ker
  have he : L.range=Submodule.span K (Set.range fun j=>rankTwoCross (M j)) := by
    have hh : L.range=E.map rankTwoCrossLin := by
      ext x
      constructor
      · rintro ⟨C,rfl⟩
        exact ⟨C.val,C.property,rfl⟩
      · rintro ⟨C,hC,rfl⟩
        exact ⟨⟨C,hC⟩,rfl⟩
    rw [hh,← hspan,Submodule.map_span,← Set.range_comp]
    rfl
  have hrank : Module.finrank K L.range≤2 := by rw [he]; exact cross_isotropic_span_le_two M hQ hpair
  have hk:=LinearMap.finrank_range_add_finrank_ker L
  have hz : 3≤Module.finrank K Z := by
    change 3≤Module.finrank K L.ker
    rw [h5] at hk
    omega
  obtain ⟨v,hv⟩:=exists_linearIndependent_of_le_finrank (R:=K) (M:=Z) (n:=3) hz
  let Z0:=Submodule.span K (Set.range v)
  let φ : Z→ₗ[K]Matrix (Fin 3) (Fin 3) K := E.subtype.comp Z.subtype
  let F:=Z0.map φ
  have hφ:Function.Injective φ := Subtype.val_injective.comp Subtype.val_injective
  have hF3 : Module.finrank K F=3 := by
    rw [← (Submodule.equivMapOfInjective φ hφ Z0).finrank_eq,finrank_span_eq_card hv,Fintype.card_fin]
  have hFE:F≤E := by
    rintro C ⟨z,hz,rfl⟩
    exact z.val.property
  have hcross : ∀ C∈F,rankTwoCross C=0 := by
    rintro C ⟨z,hz,rfl⟩
    exact LinearMap.mem_ker.mp z.property
  have hFrow : ∀ C∈F,∀ j,C 2 j=0 := by
    intro C hC j
    have hh:=hcross C hC
    fin_cases j
    · exact congrFun hh 2
    · exact congrFun hh 3
    · exact hzero C (hFE hC)
  have hFcol : ∀ C∈F,∀ j,C j 2=0 := by
    intro C hC j
    have hh:=hcross C hC
    fin_cases j
    · exact congrFun hh 0
    · exact congrFun hh 1
    · exact hzero C (hFE hC)
  exact (by omega : 14≤15).trans (native_last_two_pivots h hq G E hE hc3 hr3 hzero F hFE hF3 hFrow hFcol)

theorem basis_matrix_leftRight_two
    (bV bW:Module.Basis (Fin 3) K (Fin 3→K)) (C:Matrix (Fin 3) (Fin 3) K) :
    basisLeft bW*C*basisRight bV=LinearMap.toMatrix bV bW C.mulVecLin := by
  calc
    _=basisLeft bW*(LinearMap.toMatrix (Pi.basisFun K (Fin 3)) (Pi.basisFun K (Fin 3)) C.mulVecLin)*basisRight bV:=by
      rw [LinearMap.toMatrix_eq_toMatrix',Matrix.toMatrix'_mulVecLin]
    _=_:=by
      rw [basisLeft,basisRight,← LinearMap.toMatrix_comp (Pi.basisFun K (Fin 3)) (Pi.basisFun K (Fin 3)) bW,
        LinearMap.id_comp,← LinearMap.toMatrix_comp bV (Pi.basisFun K (Fin 3)) bW,LinearMap.comp_id]

theorem LiteralTestBasis.physical_span_eq
    {T:MatrixTape K (Fin 3) Q (Fin 3) I} {G:Finset I}
    {E:Submodule K (Matrix (Fin 3) (Fin 3) K)} {d:ℕ} (b:LiteralTestBasis T G E d) :
    Submodule.span K (Set.range fun i=>(b.test i).val)=E := by
  calc
    _=(Submodule.span K (Set.range b.test)).map E.subtype := by
      rw [Submodule.map_span,← Set.range_comp]
      rfl
    _=E:=by rw [b.test.span_eq,Submodule.map_top,Submodule.range_subtype]

theorem native_five_ranktwo_basis14
    {T:MatrixTape K (Fin 3) Q (Fin 3) I} (h:T.BrentExact) (hq:Fintype.card Q=3)
    (G:Finset I) (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hE:supported T G E)
    (h5:Module.finrank K E=5) (b:LiteralTestBasis T G E 5) (k:Fin 5)
    (hk:(b.test k).val.rank=2)
    (hSing:∀ L:Finset (Fin 5),k∈L→L.card≤3→∀ C∈b.cut L,C.det=0) :
    14≤G.card := by
  classical
  let X:=fun i:Fin 5=>(b.test i).val
  have hr : Module.finrank K (X k).mulVecLin.range=2 := by rw [Matrix.finrank_range_mulVecLin]; exact hk
  obtain ⟨bV,bW,hchart⟩:=rankTwo_linear_chart (X k).mulVecLin (by simp) (by simp) hr
  let L:=basisLeft bW
  let Li:=basisRight bW
  let R:=basisRight bV
  let Ri:=basisLeft bV
  let F:=centerGaugeLin L R
  let T':=T.gaugePS L Li R Ri
  let E':=E.map F
  let M:=fun i=>F (X i)
  have hL : L*Li=1:=basisLeftRight bW
  have hLi : Li*L=1:=basisRightLeft bW
  have hR : R*Ri=1:=basisRightLeft bV
  have hRi : Ri*R=1:=basisLeftRight bV
  have hT':T'.BrentExact:=h.gaugePS L Li R Ri hL hRi
  have hE':supported T' G E' := by
    rintro C ⟨C',hC',rfl⟩ i hi
    exact (T.gaugePS_gamma_matched L Li R Ri hLi hR C' i).trans (hE C' hC' i hi)
  have h5' : Module.finrank K E'=5 := (Submodule.equivMapOfInjective F
      (centerGaugeLin_injective L Li R Ri hLi hR) E).finrank_eq.symm.trans h5
  have hspan : Submodule.span K (Set.range M)=E' := by
    change Submodule.span K (Set.range (F ∘ X))=E.map F
    rw [Set.range_comp,← Submodule.map_span,b.physical_span_eq]
  have hdiag:M k=rankTwoDiag := by
    change basisLeft bW*(X k)*basisRight bV=rankTwoDiag
    rw [basis_matrix_leftRight_two,hchart]
  have hline (i j:Fin 5) (t:K) : (M i+M j+t • rankTwoDiag).det=0 := by
    let J:Finset (Fin 5):={k,i,j}
    have hJ : J.card≤3 := by
      change ({k,i,j}:Finset (Fin 5)).card≤3
      have ha := Finset.card_insert_le k ({i,j}:Finset (Fin 5))
      have hb := Finset.card_insert_le i ({j}:Finset (Fin 5))
      simp only [Finset.card_singleton] at hb
      omega
    have hc : X i+X j+t • X k ∈ b.cut J := by
      apply Submodule.add_mem _ (Submodule.add_mem _ (b.test_mem_cut J i (by simp [J])) (b.test_mem_cut J j (by simp [J])))
      exact Submodule.smul_mem _ _ (b.test_mem_cut J k (by simp [J]))
    have he:=hSing J (by simp [J]) hJ _ hc
    rw [← hdiag]
    change (F (X i)+F (X j)+t • F (X k)).det=0
    rw [← map_add,← map_smul,← map_add]
    change (L*(X i+X j+t • X k)*R).det=0
    rw [Matrix.det_mul,Matrix.det_mul,he,mul_zero,zero_mul]
  have hline' (i:Fin 5) (t:K) : (M i+t • rankTwoDiag).det=0 := by
    let J:Finset (Fin 5):={k,i}
    have hJ : J.card≤3 := by change ({k,i}:Finset (Fin 5)).card≤3; have hh:=Finset.card_insert_le k ({i}:Finset (Fin 5)); simp at hh; omega
    have hc : X i+t • X k∈b.cut J :=
      Submodule.add_mem _ (b.test_mem_cut J i (by simp [J]))
        (Submodule.smul_mem _ _ (b.test_mem_cut J k (by simp [J])))
    have he:=hSing J (by simp [J]) hJ _ hc
    rw [← hdiag]
    change (F (X i)+t • F (X k)).det=0
    rw [← map_smul,← map_add]
    change (L*(X i+t • X k)*R).det=0
    rw [Matrix.det_mul,Matrix.det_mul,he,mul_zero,zero_mul]
  exact native_five_isotropic_chart14 hT' hq G E' hE' h5' M hspan
    (fun i=>(rankTwo_det_singular_line (M i) (hline' i)).1)
    (fun i=>(rankTwo_det_singular_line (M i) (hline' i)).2)
    (fun i j=>(rankTwo_det_singular_line (M i+M j) (hline i j)).2)

#print axioms native_five_isotropic_chart14
#print axioms native_five_ranktwo_basis14
end M3Native
