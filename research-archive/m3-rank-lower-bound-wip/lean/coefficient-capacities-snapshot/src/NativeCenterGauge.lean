import NativePhysicalGauge
import DiagonalCenterFive
import PencilCoordinates
import PartialFullDoubleBank
/-! Express a normalized physical centralizer in an eigenbasis while
retaining exact native matrix-multiplication support. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K Q I:Type*} [Field K] [Fintype Q] [Fintype I] [Nonempty Q]

noncomputable def basisRight (b:Module.Basis (Fin 3) K (Fin 3→K)) : Matrix (Fin 3) (Fin 3) K :=
  LinearMap.toMatrix b (Pi.basisFun K (Fin 3)) LinearMap.id

noncomputable def basisLeft (b:Module.Basis (Fin 3) K (Fin 3→K)) : Matrix (Fin 3) (Fin 3) K :=
  LinearMap.toMatrix (Pi.basisFun K (Fin 3)) b LinearMap.id

theorem basisLeftRight (b:Module.Basis (Fin 3) K (Fin 3→K)) : basisLeft b*basisRight b=1 := by
  rw [basisLeft,basisRight,← LinearMap.toMatrix_comp b (Pi.basisFun K (Fin 3)) b,
    LinearMap.id_comp,LinearMap.toMatrix_id]

theorem basisRightLeft (b:Module.Basis (Fin 3) K (Fin 3→K)) : basisRight b*basisLeft b=1 := by
  rw [basisLeft,basisRight,← LinearMap.toMatrix_comp (Pi.basisFun K (Fin 3)) b (Pi.basisFun K (Fin 3)),
    LinearMap.id_comp,LinearMap.toMatrix_id]

theorem basis_matrix_leftRight (b:Module.Basis (Fin 3) K (Fin 3→K))
    (C:Matrix (Fin 3) (Fin 3) K) :
    basisLeft b*C*basisRight b=LinearMap.toMatrix b b C.mulVecLin := by
  calc
    _=basisLeft b*(LinearMap.toMatrix (Pi.basisFun K (Fin 3)) (Pi.basisFun K (Fin 3)) C.mulVecLin)*basisRight b:=by
      rw [LinearMap.toMatrix_eq_toMatrix',Matrix.toMatrix'_mulVecLin]
    _=_:=by
      rw [basisLeft,basisRight,← LinearMap.toMatrix_comp (Pi.basisFun K (Fin 3)) (Pi.basisFun K (Fin 3)) b,
        LinearMap.id_comp,← LinearMap.toMatrix_comp b (Pi.basisFun K (Fin 3)) b,LinearMap.comp_id]

def centerGaugeLin (L R:Matrix (Fin 3) (Fin 3) K) :
    Matrix (Fin 3) (Fin 3) K→ₗ[K]Matrix (Fin 3) (Fin 3) K where
  toFun C:=L*C*R
  map_add' C D:=by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' c C:=by simp [Matrix.mul_smul,Matrix.smul_mul]

theorem centerGaugeLin_injective (L Li R Ri:Matrix (Fin 3) (Fin 3) K)
    (hL:Li*L=1) (hR:R*Ri=1) : Function.Injective (centerGaugeLin L R) := by
  intro C D he
  have hh:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>Li*M*Ri) he
  change Li*(L*C*R)*Ri=Li*(L*D*R)*Ri at hh
  have h (X:Matrix (Fin 3) (Fin 3) K): Li*(L*X*R)*Ri=X := by
    calc
      _=(Li*L)*X*(R*Ri):=by simp [Matrix.mul_assoc]
      _=X:=by rw [hL,hR,Matrix.one_mul,Matrix.mul_one]
  simpa only [h C,h D] using hh

theorem native_center_gauge
    {T:MatrixTape K (Fin 3) Q (Fin 3) I} (h:T.BrentExact)
    (G:Finset I) (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hE:supported T G E)
    (A D:Matrix (Fin 3) (Fin 3) K) (hA:A.det≠0) (hAE:A∈E)
    (hC:∀ C∈E,Commute (A⁻¹*D) (A⁻¹*C))
    (b:Module.Basis (Fin 3) K (Fin 3→K)) (a:Fin 3→K)
    (ha:∀ i,(A⁻¹*D).mulVecLin (b i)=a i • b i) :
    ∃ T':MatrixTape K (Fin 3) Q (Fin 3) I,∃ E':Submodule K (Matrix (Fin 3) (Fin 3) K),
      T'.BrentExact∧supported T' G E'∧Module.finrank K E'=Module.finrank K E∧
      E'≤diagonalCenter a∧(1:Matrix (Fin 3) (Fin 3) K)∈E' := by
  classical
  let L:=basisLeft b*A⁻¹
  let Li:=A*basisRight b
  let R:=basisRight b
  let Ri:=basisLeft b
  have hL : L*Li=1 := by
    change (basisLeft b*A⁻¹)*(A*basisRight b)=1
    calc
      _=basisLeft b*(A⁻¹*A)*basisRight b:=by simp [Matrix.mul_assoc]
      _=1:=by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),Matrix.mul_one,basisLeftRight]
  have hLi : Li*L=1 := by
    change (A*basisRight b)*(basisLeft b*A⁻¹)=1
    calc
      _=A*(basisRight b*basisLeft b)*A⁻¹:=by simp [Matrix.mul_assoc]
      _=1:=by rw [basisRightLeft,Matrix.mul_one,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA)]
  have hR : R*Ri=1:=basisRightLeft b
  have hRi : Ri*R=1:=basisLeftRight b
  let F:=centerGaugeLin L R
  let T':=T.gaugePS L Li R Ri
  let E':=E.map F
  have hF : Function.Injective F := centerGaugeLin_injective L Li R Ri hLi hR
  refine ⟨T',E',h.gaugePS L Li R Ri hL hRi,?_,?_,?_,?_⟩
  · intro C hC i hi
    obtain ⟨C',hC',rfl⟩:=Submodule.mem_map.mp hC
    exact (T.gaugePS_gamma_matched L Li R Ri hLi hR C' i).trans (hE C' hC' i hi)
  · exact (Submodule.equivMapOfInjective F hF E).finrank_eq.symm
  · rintro C ⟨C',hC',rfl⟩
    apply commute_diagonal_mem_center
    have he:=hC C' hC'
    have hmd : Commute (LinearMap.toMatrix b b (A⁻¹*D).mulVecLin)
        (LinearMap.toMatrix b b (A⁻¹*C').mulVecLin) := by
      change LinearMap.toMatrix b b (A⁻¹*D).mulVecLin*LinearMap.toMatrix b b (A⁻¹*C').mulVecLin=
        LinearMap.toMatrix b b (A⁻¹*C').mulVecLin*LinearMap.toMatrix b b (A⁻¹*D).mulVecLin
      rw [← LinearMap.toMatrix_comp b b b,← LinearMap.toMatrix_comp b b b,
        ← Matrix.mulVecLin_mul,← Matrix.mulVecLin_mul,he.eq]
    rw [eigenbasis_matrix_diagonal b _ a ha,← basis_matrix_leftRight] at hmd
    change Commute (Matrix.diagonal a) (basisLeft b*(A⁻¹*C')*basisRight b) at hmd
    change Commute (Matrix.diagonal a) ((basisLeft b*A⁻¹)*C'*basisRight b)
    simpa [Matrix.mul_assoc] using hmd
  · refine ⟨A,hAE,?_⟩
    change (basisLeft b*A⁻¹)*A*basisRight b=1
    calc
      _=basisLeft b*(A⁻¹*A)*basisRight b:=by simp [Matrix.mul_assoc]
      _=1:=by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),Matrix.mul_one,basisLeftRight]

theorem native_center_01_support_fourteen
    {T:MatrixTape K (Fin 3) Q (Fin 3) I} (h:T.BrentExact) (hq:Fintype.card Q=3)
    (G:Finset I) (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hE:supported T G E)
    (h5:Module.finrank K E=5) (a:Fin 3→K) (h01:a 0=a 1) (h12:a 1≠a 2)
    (hc:E≤diagonalCenter a) (hI:(1:Matrix (Fin 3) (Fin 3) K)∈E) :
    14≤G.card := by
  classical
  let H:=coordinatePlane01 (K:=K)
  have hHE : doubleBank H H≤E:=diagonalCenter_01_full_doubleBank a h01 h12 E hc h5
  have hU9 : 9≤Module.finrank K (activeU T G) := by
    have he:=col_mass_to_U h G E hE
    have hcol : colAggregate E=⊤ := by
      apply eq_top_iff.mpr
      intro x hx
      have hh : ∀ i:Fin 3,(Pi.single i (1:K) : Fin 3→K)∈colAggregate E := by
        intro i
        apply Submodule.subset_span
        refine ⟨1,hI,i,?_⟩
        funext j
        simp [Pi.single_apply,Matrix.one_apply,eq_comm]
      rw [← (Pi.basisFun K (Fin 3)).sum_repr x]
      apply Submodule.sum_mem
      intro i hi
      exact Submodule.smul_mem _ _ (by simpa [Pi.basisFun_apply] using hh i)
    rw [hcol,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,hq] at he
    exact he
  have hn := full_doubleBank_projected_U_budget (T:=T) hq G H H coordinatePlane01_dim coordinatePlane01_dim
    (nativeThirdExact_of_exact h _) (fun C hC i hi=>hE C (hHE hC) i hi)
  omega

#print axioms native_center_gauge
#print axioms native_center_01_support_fourteen
end M3Native
