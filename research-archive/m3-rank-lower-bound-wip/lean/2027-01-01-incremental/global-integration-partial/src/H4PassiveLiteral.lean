import H4ResponsePair
import H5ProjectedCommonColumn

/-! Zero response at an active affine node kills the two evaluated
chain directions. The projected literal bank is rank one, with
its matched row equal to the conic direction. Generic projected
pair reflection then gives a literal rank-one V with a fixed row
reference, without any projective-geometry classification. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

theorem matched_passive_projected_outer
    (M:Matrix (Fin 2) (Fin 3) F) (c0 c1 c2:Fin 3→F) (t:F)
    (h0:M.mulVec c0+t • M.mulVec c1=0) (h1:M.mulVec c1+t • M.mulVec c2=0):
    M*chainRightGauge c0 c1 c2=Matrix.vecMulVec (M.mulVec c2) (affineQuad t) := by
  have h1':M.mulVec c1=-(t • M.mulVec c2):=eq_neg_of_add_eq_zero_left h1
  have h0':M.mulVec c0=(t^2) • M.mulVec c2:=by
    calc
      _=-(t • M.mulVec c1):=eq_neg_of_add_eq_zero_left h0
      _=_:=by rw [h1',smul_neg,neg_neg,smul_smul,pow_two]
  have he:=chainRightGauge_col c0 c1 c2
  ext p j
  change (M.mulVec ((chainRightGauge c0 c1 c2).col j)) p=(M.mulVec c2 p)*affineQuad t j
  fin_cases j
  · change (M.mulVec ((chainRightGauge c0 c1 c2).col 0)) p=(M.mulVec c2 p)*affineQuad t 0
    rw [he.1];simp [affineQuad]
  · change (M.mulVec ((chainRightGauge c0 c1 c2).col 1)) p=(M.mulVec c2 p)*affineQuad t 1
    rw [he.2.1,Matrix.mulVec_neg,h1',neg_neg];simp [Pi.smul_apply,smul_eq_mul,affineQuad,mul_comm]
  · change (M.mulVec ((chainRightGauge c0 c1 c2).col 2)) p=(M.mulVec c2 p)*affineQuad t 2
    rw [he.2.2,h0'];simp [Pi.smul_apply,smul_eq_mul,affineQuad,mul_comm]

theorem matched_passive_ungauged_outer
    (M:Matrix (Fin 2) (Fin 3) F) (c0 c1 c2:Fin 3→F) (t:F)
    (hG:(chainRightGauge c0 c1 c2).det≠0)
    (h0:M.mulVec c0+t • M.mulVec c1=0) (h1:M.mulVec c1+t • M.mulVec c2=0):
    M=Matrix.vecMulVec (M.mulVec c2) (affineQuad t ᵥ* (chainRightGauge c0 c1 c2)⁻¹) := by
  have hh:=congrArg (fun A:Matrix (Fin 2) (Fin 3) F=>A*(chainRightGauge c0 c1 c2)⁻¹)
    (matched_passive_projected_outer M c0 c1 c2 t h0 h1)
  rwa [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG),Matrix.mul_one,Matrix.vecMulVec_mul] at hh

variable {K:Type*} [Field K] [IsAlgClosed K]

theorem literal_outer_of_projected_outer
    (V:MatThree K) (hV:V≠0) (probe:Fin 2→Fin 3→SourceField K)
    (hp:LinearIndependent (SourceField K) probe) (he:∀j,dotProduct (probe j) (symbolicSource K)=0)
    (u:Fin 2→SourceField K) (r:Fin 3→SourceField K)
    (h:projectedVBank probe (V.map (sourceEmbedding K))=Matrix.vecMulVec u r):
    ∃ a b:Fin 3→K,a≠0∧b≠0∧V=Matrix.vecMulVec a b := by
  obtain ⟨j,hj⟩:∃j,V.col j≠0:=by
    by_contra hn
    push Not at hn
    apply hV
    ext p q
    exact congrFun (hn q) p
  let a:=V.col j
  have hCol(k:Fin 3):probeLin probe (sourceConstVec (V.col k))=r k • u:=by
    have hh:=congrArg (fun M:Matrix (Fin 2) (Fin 3) (SourceField K)=>M.col k) h
    rw [projectedBank_col_eq] at hh
    funext p
    have hz:=congrFun hh p
    change probeLin probe (sourceConstVec (V.col k)) p=u p*r k at hz
    simpa [Pi.smul_apply,smul_eq_mul,mul_comm] using hz
  have hjr:r j≠0:=by
    intro hz
    exact symbolic_projected_column_nonzero probe hp he a hj (by rw [show a=V.col j from rfl,hCol,hz,zero_smul])
  have hmem(k:Fin 3):V.col k∈K∙a:=by
    apply projected_column_literal_proportional probe hp he _ a hj
    refine Submodule.mem_span_singleton.mpr ⟨r k/r j,?_⟩
    rw [show a=V.col j from rfl,hCol,hCol,smul_smul,div_mul_cancel₀ _ hjr]
  choose b hb using fun k=>Submodule.mem_span_singleton.mp (hmem k)
  have hEq:V=Matrix.vecMulVec a b:=by
    ext p k
    have hz:=congrFun (hb k) p
    exact (by simpa [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_comm,a] using hz.symm)
  have hb0:b≠0:=by intro hz;apply hV;rw [hEq,hz,Matrix.vecMulVec_zero]
  exact ⟨a,b,hj,hb0,hEq⟩

theorem passive_literal_reference
    (V:MatThree K) (hV:V≠0) (probe:Fin 2→Fin 3→SourceField K)
    (hp:LinearIndependent (SourceField K) probe) (he:∀j,dotProduct (probe j) (symbolicSource K)=0)
    (c0 c1 c2:Fin 3→SourceField K) (t:SourceField K)
    (hG:(chainRightGauge c0 c1 c2).det≠0)
    (h0:let M:=projectedVBank probe (V.map (sourceEmbedding K));M.mulVec c0+t • M.mulVec c1=0)
    (h1:let M:=projectedVBank probe (V.map (sourceEmbedding K));M.mulVec c1+t • M.mulVec c2=0):
    ∃ a b:Fin 3→K,∃tau:SourceField K,a≠0∧b≠0∧tau≠0∧V=Matrix.vecMulVec a b∧
      (chainRightGauge c0 c1 c2).transpose.mulVec (sourceConstVec b)=tau • affineQuad t := by
  let F:=SourceField K
  let M:=projectedVBank probe (V.map (sourceEmbedding K))
  let H:=chainRightGauge c0 c1 c2
  have hM:=matched_passive_ungauged_outer M c0 c1 c2 t hG h0 h1
  obtain ⟨a,b,ha,hb,hVab⟩:=literal_outer_of_projected_outer V hV probe hp he _ _ hM
  have hOuter:M*H=Matrix.vecMulVec (probeLin probe (sourceConstVec a)) (H.transpose.mulVec (sourceConstVec b)):=by
    have he:V.map (sourceEmbedding K)=Matrix.vecMulVec (sourceConstVec a) (sourceConstVec b):=by
      rw [hVab];ext i j;simp [sourceConstVec,Matrix.vecMulVec_apply,map_mul]
    change ((Matrix.of probe)*(V.map (sourceEmbedding K)))*H=_
    rw [he,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.mulVec_transpose]
    rfl
  have hAligned:=matched_passive_projected_outer M c0 c1 c2 t h0 h1
  obtain ⟨p,hp0⟩:=M3Pointcap.exists_nonzero_coord (symbolic_projected_column_nonzero probe hp he a ha)
  let tau:=M.mulVec c2 p/probeLin probe (sourceConstVec a) p
  have hTau:H.transpose.mulVec (sourceConstVec b)=tau • affineQuad t:=by
    funext j
    have hh:=congrFun (congrFun (hOuter.symm.trans hAligned) p) j
    change probeLin probe (sourceConstVec a) p*(H.transpose.mulVec (sourceConstVec b) j)=M.mulVec c2 p*affineQuad t j at hh
    change H.transpose.mulVec (sourceConstVec b) j=tau*affineQuad t j
    dsimp [tau]
    field_simp [hp0]
    linear_combination hh
  have hTau0:tau≠0:=by
    intro hz
    rw [hz,zero_smul] at hTau
    have hdet:H.transpose.det≠0:=by rw [Matrix.det_transpose];exact hG
    have hinj:=Matrix.mulVec_injective_of_det_ne_zero hdet
    have hb':sourceConstVec b=0:=hinj (hTau.trans (Matrix.mulVec_zero _).symm)
    exact hb (funext fun j=>(sourceEmbedding K).injective (by simpa [sourceConstVec] using congrFun hb' j))
  exact ⟨a,b,tau,ha,hb,hTau0,hVab,hTau⟩

set_option pp.fullNames true
#print axioms matched_passive_projected_outer
#print axioms matched_passive_ungauged_outer
#print axioms literal_outer_of_projected_outer
#print axioms passive_literal_reference
end M3Integration
