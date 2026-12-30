import NormalSecondFamily
import NormalTraceAdjustment
/-! Exact physical first-conductor maps are joint symmetrizers, even
on a tape with an arbitrary missing normal space. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K P Q S I : Type*} [Field K] [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Nonempty P]

theorem matrixRowFamilyLin_apply
    (A:Matrix S Q K) (v:S→K) :
    matrixRowFamilyLin A v=Matrix.vecMul v A := by
  funext q
  exact Finset.sum_congr rfl (fun i hi=>mul_comm _ _)

theorem MatrixTape.RestrictedExact.normal_physicalE_joint_le
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N))
    (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hN:7≤Module.finrank K (normalTests N))
    (eta : Q→K) (heta : eta∉normalRankOneColumns N) :
    (T.physicalE eta).map matrixRowFamilyLin ≤ MMRank.jointSymmetrizer (h.normalBfamily eta) := by
  let L:= (MMRank.jointSymmetrizer (h.normalBfamily eta)).comap
    (matrixRowFamilyLin (K:=K) (S:=P) (Q:=S))
  have hle:T.conductorE eta≤L.map T.gammaLin := by
    apply Submodule.span_le.mpr
    rintro w ⟨m,hm,d,hd,rfl⟩
    obtain ⟨v,rfl⟩:=hm
    obtain ⟨C,hC⟩:=T.exists_conductor_rep eta d hd
    have hc:C v∈L := by
      intro z u w
      change h.normalBfamily eta z u (matrixRowFamilyLin (C v) w)=
        h.normalBfamily eta z w (matrixRowFamilyLin (C v) u)
      rw [matrixRowFamilyLin_apply,matrixRowFamilyLin_apply,h.normalBfamily_apply,h.normalBfamily_apply]
      change Matrix.vecMul (Matrix.vecMul w (C v)) (h.normalBmat eta z u)=
        Matrix.vecMul (Matrix.vecMul u (C v)) (h.normalBmat eta z w)
      rw [Matrix.vecMul_vecMul,Matrix.vecMul_vecMul]
      exact h.conductor_symmetrizer eta heta d z.val C (h.normalBmat eta z)
        hC (fun u=>(h.normalBmat_mem eta z u).1)
        (fun u i=>congrFun (h.normalBmat_beta eta z u) i) w u v
    exact ⟨C v,hc,funext (hC v)⟩
  rintro _ ⟨C,hC,rfl⟩
  obtain ⟨C',hC',he⟩:=hle hC
  exact (h.gamma_injective_codim2 hq hs hN he) ▸ hC'

theorem MatrixTape.RestrictedExact.normal_physicalE_finrank_sym
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N))
    (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hN:7≤Module.finrank K (normalTests N))
    (eta : Q→K) (heta : eta∉normalRankOneColumns N) :
    Module.finrank K (T.physicalE eta)≤Module.finrank K (MMRank.jointSymmetrizer (h.normalBfamily eta)) := by
  have he:Module.finrank K ((T.physicalE eta).map matrixRowFamilyLin)=Module.finrank K (T.physicalE eta) :=
    (Submodule.equivMapOfInjective _ matrixRowFamilyLin_injective _).finrank_eq.symm
  rw [← he]
  exact Submodule.finrank_mono (h.normal_physicalE_joint_le hq hs hN eta heta)

noncomputable def MatrixTape.RestrictedExact.normalBperp
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N)) (eta : Q→K) :
    T.normalConductorZ N eta→ₗ[K](P→K)→ₗ[K](S→K)→ₗ[K](dotLin eta).ker where
  toFun z := {
    toFun u := (h.normalBfamily eta z u).codRestrict _ (h.normalBfamily_perp eta z u)
    map_add' u v:=by ext s q; simp [map_add]
    map_smul' a u:=by ext s q; simp [map_smul] }
  map_add' z w:=by ext u s q; simp [map_add]
  map_smul' a z:=by ext u s q; simp [map_smul]

theorem MatrixTape.RestrictedExact.normalBperp_nz
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N)) (eta : Q→K) (h1 : 1∈T.maskSpace eta)
    (hnz : ∀ u:P→K,u≠0→∀ B∈normalTests N,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (z : T.normalConductorZ N eta) (u : P→K) :
    h.normalBperp eta z u=0→z=0∨u=0 := by
  intro he
  apply h.normalBfamily_nz eta h1 hnz z u
  ext s q
  exact congrFun (congrArg Subtype.val (LinearMap.congr_fun he s)) q

theorem MatrixTape.RestrictedExact.normalBperp_joint
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N)) (eta : Q→K) :
    MMRank.jointSymmetrizer (h.normalBperp eta)=MMRank.jointSymmetrizer (h.normalBfamily eta) := by
  ext C
  constructor
  · intro hc z u v
    exact congrArg Subtype.val (hc z u v)
  · intro hc z u v
    exact Subtype.ext (hc z u v)

variable [DecidableEq S]

noncomputable def perpFamilyToMat (eta : Q→K) :
    ((S→K)→ₗ[K](dotLin eta).ker)→ₗ[K]Matrix S Q K where
  toFun F:=((dotLin eta).ker.subtype.comp F).toMatrix'ᵀ
  map_add' F G:=by simp [LinearMap.comp_add,Matrix.transpose_add]
  map_smul' a F:=by simp [LinearMap.comp_smul,Matrix.transpose_smul]

theorem MatrixTape.RestrictedExact.normalBperp_toMat
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N)) (eta : Q→K)
    (z : T.normalConductorZ N eta) (u : P→K) :
    perpFamilyToMat eta (h.normalBperp eta z u)=h.normalBmat eta z u := by
  change ((matrixRowFamilyLin (h.normalBmat eta z u)).toMatrix')ᵀ=h.normalBmat eta z u
  rw [show matrixRowFamilyLin (h.normalBmat eta z u)=(h.normalBmat eta z u).transpose.mulVecLin from rfl,
    Matrix.toMatrix'_mulVecLin,Matrix.transpose_transpose]

theorem MatrixTape.RestrictedExact.normalBperp_span_budget
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N)) (eta : Q→K) :
    Module.finrank K (productSpan (T.maskSpace eta) (T.normalConductorZ N eta))≤
      Module.finrank K (⨆ z, (h.normalBperp eta z).range : Submodule K ((S→K)→ₗ[K](dotLin eta).ker)) := by
  let L := (⨆ z, (h.normalBperp eta z).range : Submodule K ((S→K)→ₗ[K](dotLin eta).ker))
  let F:=T.betaLin.comp (perpFamilyToMat eta)
  have he:productSpan (T.maskSpace eta) (T.normalConductorZ N eta)≤L.map F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,hm,z,hz,rfl⟩
    obtain ⟨u,rfl⟩:=hm
    refine ⟨h.normalBperp eta ⟨z,hz⟩ u,?_,?_⟩
    · exact (le_iSup (fun z=>(h.normalBperp eta z).range) (⟨z,hz⟩)) ⟨u,rfl⟩
    · change T.betaLin (perpFamilyToMat eta (h.normalBperp eta ⟨z,hz⟩ u))=_
      rw [h.normalBperp_toMat,h.normalBmat_beta]
  exact (Submodule.finrank_mono he).trans (Submodule.finrank_map_le _ _)

theorem normal_factor_left_kernel
    {N : Matrix Q S K} {T : MatrixTape K P Q S I}
    (h : T.RestrictedExact (normalTests (K∙N))) (eta : Q→K)
    (L:(P→K)≃ₗ[K]Module.Dual K (S→K))
    (f:T.normalConductorZ (K∙N) eta→ₗ[K](dotLin eta).ker)
    (hf:∀ z u s,h.normalBfamily eta z u s=(L u s) • (f z).val) :
    ∀ z,Matrix.vecMul (f z).val N=0 := by
  classical
  intro z
  funext k
  let x:S→K:=Pi.single k 1
  let u:=L.symm (dotLin x)
  have hmat : h.normalBmat eta z u=Matrix.vecMulVec x (f z).val := by
    ext s q
    have he:=hf z u (Pi.single s 1)
    rw [show L u=dotLin x from L.apply_symm_apply _] at he
    rw [h.normalBfamily_apply] at he
    have hh:=congrFun he q
    change (Matrix.vecMul (Pi.single s 1) (h.normalBmat eta z u)) q=
      (dotLin x (Pi.single s 1))*((f z).val q) at hh
    rw [Matrix.single_one_vecMul] at hh
    rw [show dotLin x (Pi.single s 1)=x s from by change dotProduct x (Pi.single s 1)=_; rw [dotProduct_single,mul_one]] at hh
    exact hh
  have ht:traceLinearMap (h.normalBmat eta z u) N=0 :=
    (normalTests_singleton_iff N _).mp (h.normalBmat_mem eta z u).1
  rw [hmat,traceNormal_outer_eval,Matrix.dotProduct_mulVec] at ht
  change dotProduct (Matrix.vecMul (f z).val N) (Pi.single k 1)=0 at ht
  rw [dotProduct_single,mul_one] at ht
  exact ht

#print axioms MatrixTape.RestrictedExact.normal_physicalE_finrank_sym
#print axioms MatrixTape.RestrictedExact.normalBperp_span_budget
#print axioms normal_factor_left_kernel
end M3Foundation
