import H5ZeroRestriction
import MovingHankelPhysicalNormal

/-! Off-conic evaluation gives two independent short-pencil image
vectors. Projected annihilation forces the literal V matrix to be
singular, then literal annihilation fixes a physical row normal to
that entire image plane. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor
variable {F:Type*} [Field F]

theorem shifted_short_eval (G:MatThree F) (x:Fin 2×Fin 3→F) (a:Fin 3→F)
    (hG:G.mulVec a=a) (j:Fin 2):
    (longPhysicalLin G (shortToLong j x)).mulVec a=
      a (Fin.castLE (by decide:2≤3) j) • (fun s=>x (0,s))+
      a ⟨j.val+1,by omega⟩ • (fun s=>x (1,s)) := by
  change ((Matrix.of fun s p=>shortToLong j x (p,s))*G).mulVec a=_
  rw [←Matrix.mulVec_mulVec,hG]
  funext s
  fin_cases j <;> simp [shortToLong,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem two_eval_to_two_vectors {V:Type*} [AddCommGroup V] [Module F V]
    (a b c:F) (h:a*c-b^2≠0) (u v:V)
    (h0:a • u+b • v=0) (h1:b • u+c • v=0):u=0∧v=0 := by
  have hu:(a*c-b^2) • u=0:=by
    calc
      _ = c • (a • u+b • v)-b • (b • u+c • v):=by simp only [smul_add,smul_smul,sub_smul,pow_two];rw [mul_comm c a,mul_comm c b];abel
      _=0:=by rw [h0,h1,smul_zero,smul_zero,sub_zero]
  have hv:(a*c-b^2) • v=0:=by
    calc
      _ = a • (b • u+c • v)-b • (a • u+b • v):=by simp only [smul_add,smul_smul,sub_smul,pow_two];rw [mul_comm a b];abel
      _=0:=by rw [h0,h1,smul_zero,smul_zero,sub_zero]
  exact ⟨(smul_eq_zero.mp hu).resolve_left h,(smul_eq_zero.mp hv).resolve_left h⟩

variable {K:Type*} [Field K] [IsAlgClosed K]

theorem independent_vectors_projected_V_kernel_forces_literal_row
    (V:MatThree K) (hV:V≠0)
    (probe:Fin 2→Fin 3→SourceField K) (hp:LinearIndependent (SourceField K) probe)
    (he:∀j,dotProduct (probe j) (symbolicSource K)=0)
    (u v:Fin 3→SourceField K) (huv:LinearIndependent (SourceField K) (![u,v]:Fin 2→Fin 3→SourceField K))
    (hu:probeLin probe ((V.map (sourceEmbedding K)).mulVec u)=0)
    (hv:probeLin probe ((V.map (sourceEmbedding K)).mulVec v)=0):
    ∃r:Fin 3→K,r≠0∧dotProduct (sourceConstVec r) u=0∧dotProduct (sourceConstVec r) v=0 := by
  let F:=SourceField K
  let A:=V.map (sourceEmbedding K)
  have hline:=probeLin_ker_eq_line _ (symbolicSource_ne_zero K) probe hp he
  have hmem(w:Fin 3→F)(hw:probeLin probe (A.mulVec w)=0):A.mulVec w∈F∙symbolicSource K:=by
    rw [←hline]
    exact LinearMap.mem_ker.mpr hw
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp (hmem u hu)
  obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp (hmem v hv)
  have hdet:V.det=0:=by
    by_contra hn
    have hA:A.det≠0:=by change ((sourceEmbedding K).mapMatrix V).det≠0;rw [←RingHom.map_det];exact map_ne_zero _ |>.mpr hn
    have hInject:=Matrix.mulVec_injective_of_det_ne_zero hA
    by_cases h0:a=0
    · have hzu:A.mulVec u=0:=by rw [←ha,h0,zero_smul]
      exact huv.ne_zero 0 (hInject (hzu.trans (Matrix.mulVec_zero A).symm))
    · have hz:A.mulVec (b • u-a • v)=0:=by rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,←ha,←hb,smul_smul,smul_smul,mul_comm a b,sub_self]
      have hzero:b • u-a • v=0:=hInject (hz.trans (Matrix.mulVec_zero A).symm)
      have hsum:∑j:Fin 2,(![b,-a]:Fin 2→F) j • (![u,v]:Fin 2→Fin 3→F) j=0:=by simpa [Fin.sum_univ_two,neg_smul,sub_eq_add_neg] using hzero
      exact h0 (neg_eq_zero.mp (Fintype.linearIndependent_iff.mp huv ![b,-a] hsum 1))
  have ha0:a=0:=fixed_plane_source_intersection_zero V hdet u a ha.symm
  have hb0:b=0:=fixed_plane_source_intersection_zero V hdet v b hb.symm
  have hu0:A.mulVec u=0:=by rw [←ha,ha0,zero_smul]
  have hv0:A.mulVec v=0:=by rw [←hb,hb0,zero_smul]
  obtain ⟨j,hj⟩:∃j,V.row j≠0:=by
    by_contra hn
    push Not at hn
    exact hV (Matrix.ext fun p q=>congrFun (hn p) q)
  exact ⟨V.row j,hj,congrFun hu0 j,congrFun hv0 j⟩

theorem fixed_row_projection_matrix (r:Fin 3→K) (hr:r≠0):
    ∃H:MatThree K,H.det=0∧∀x:Fin 3→SourceField K,
      dotProduct (sourceConstVec r) x=0→(H.map (sourceEmbedding K)).mulVec x=x := by
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hr
  let e:Fin 3→K:=(r j)⁻¹ • Pi.single j 1
  have hre:dotProduct r e=1:=by rw [dotProduct_smul,dotProduct_single_one,smul_eq_mul,inv_mul_cancel₀ hj]
  let H:MatThree K:=1-Matrix.vecMulVec e r
  have he:e≠0:=by intro hz;rw [hz,dotProduct_zero] at hre;exact zero_ne_one hre
  have hH:H.mulVec e=0:=by
    simp [H,Matrix.sub_mulVec,Matrix.vecMulVec_mulVec,op_smul_eq_smul,hre]
  have hd:H.det=0:=Matrix.exists_mulVec_eq_zero_iff.mp ⟨e,he,hH⟩
  refine ⟨H,hd,?_⟩
  intro x hx
  change ((1-Matrix.vecMulVec e r:MatThree K).map (sourceEmbedding K)).mulVec x=x
  have hmap:(Matrix.vecMulVec e r).map (sourceEmbedding K)=Matrix.vecMulVec (sourceConstVec e) (sourceConstVec r):=by
    ext i j
    simp [sourceConstVec,Matrix.vecMulVec_apply,map_mul]
  rw [Matrix.map_sub _ (map_sub (sourceEmbedding K)),hmap, Matrix.map_one _ (map_zero _) (map_one _)]
  simp [Matrix.sub_mulVec,Matrix.vecMulVec_mulVec,op_smul_eq_smul,hx]

set_option pp.fullNames true
#print axioms shifted_short_eval
#print axioms two_eval_to_two_vectors
#print axioms independent_vectors_projected_V_kernel_forces_literal_row
#print axioms fixed_row_projection_matrix
end M3Integration
