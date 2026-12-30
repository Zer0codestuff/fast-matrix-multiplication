import RestrictedCodeBudget
import MMRank.JointSymmetrizerFactorShort
import MMRank.JointSymmetrizerNZDimension
/-! Exact second-conductor family on a restricted physical tape. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K P Q S I : Type*} [Field K] [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

noncomputable def MatrixTape.RestrictedExact.normalZeroBetaEquiv [Nonempty P]
    {T : MatrixTape K P Q S I}
    {N : Submodule K (Matrix Q S K)} (h : T.RestrictedExact (normalTests N))
    (eta : Q→K) :
    (normalTests N⊓(rightApply (S:=S) eta).ker : Submodule K (Matrix S Q K))
      ≃ₗ[K]T.normalZeroBetaCode N eta := by
  let X:=normalTests N⊓(rightApply (S:=S) eta).ker
  let F:= (T.betaLin.domRestrict X).codRestrict (T.normalZeroBetaCode N eta)
    (fun x=>Submodule.mem_map.mpr ⟨x.val,x.property,rfl⟩)
  apply LinearEquiv.ofBijective F
  constructor
  · intro x y he
    have hxy : (T.betaLin.comp (normalTests N).subtype) ⟨x.val,x.property.1⟩ =
      (T.betaLin.comp (normalTests N).subtype) ⟨y.val,y.property.1⟩ := congrArg Subtype.val he
    exact Subtype.ext (congrArg (fun z : ↥(normalTests N)=>z.val) (h.beta_injective hxy))
  · intro b
    obtain ⟨B,hB,he⟩:=Submodule.mem_map.mp b.property
    exact ⟨⟨B,hB⟩,Subtype.ext he⟩

theorem MatrixTape.RestrictedExact.normalZeroBetaEquiv_apply [Nonempty P]
    {T : MatrixTape K P Q S I}
    {N : Submodule K (Matrix Q S K)} (h : T.RestrictedExact (normalTests N))
    (eta : Q→K) (B : (normalTests N⊓(rightApply (S:=S) eta).ker : Submodule K (Matrix S Q K))) :
    (h.normalZeroBetaEquiv eta B).val=T.betaLin B.val := rfl

def MatrixTape.normalBetaProduct (T : MatrixTape K P Q S I)
    (N : Submodule K (Matrix Q S K)) (eta : Q→K) :
    T.normalConductorZ N eta→ₗ[K](P→K)→ₗ[K]T.normalZeroBetaCode N eta where
  toFun z := {
    toFun u:=⟨T.maskLin eta u*z.val,z.property _ ⟨u,rfl⟩⟩
    map_add' u v:=Subtype.ext (by change T.maskLin eta (u+v)*z.val=T.maskLin eta u*z.val+T.maskLin eta v*z.val; rw [map_add,add_mul])
    map_smul' c u:=Subtype.ext (by funext i; simp [Pi.mul_apply,Pi.smul_apply,mul_assoc]) }
  map_add' z w:=by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    change T.maskLin eta u*(z.val+w.val)=T.maskLin eta u*z.val+T.maskLin eta u*w.val
    exact mul_add _ _ _
  map_smul' c z:=by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    funext i
    change T.maskLin eta u i*(c*z.val i)=c*(T.maskLin eta u i*z.val i)
    ring

noncomputable def MatrixTape.RestrictedExact.normalBmat [Nonempty P]
    {T : MatrixTape K P Q S I}
    {N : Submodule K (Matrix Q S K)} (h : T.RestrictedExact (normalTests N))
    (eta : Q→K) :
    T.normalConductorZ N eta→ₗ[K](P→K)→ₗ[K]Matrix S Q K where
  toFun z := (normalTests N⊓(rightApply (S:=S) eta).ker).subtype.comp
    ((h.normalZeroBetaEquiv eta).symm.toLinearMap.comp (T.normalBetaProduct N eta z))
  map_add' z w:=by
    ext u s q
    simp [LinearMap.comp_apply,map_add]
  map_smul' c z:=by
    ext u s q
    simp [LinearMap.comp_apply,map_smul]

theorem MatrixTape.RestrictedExact.normalBmat_mem [Nonempty P]
    {T : MatrixTape K P Q S I}
    {N : Submodule K (Matrix Q S K)} (h : T.RestrictedExact (normalTests N))
    (eta : Q→K) (z : T.normalConductorZ N eta) (u : P→K) :
    h.normalBmat eta z u ∈ normalTests N⊓(rightApply (S:=S) eta).ker :=
  ((h.normalZeroBetaEquiv eta).symm (T.normalBetaProduct N eta z u)).property

theorem MatrixTape.RestrictedExact.normalBmat_beta [Nonempty P]
    {T : MatrixTape K P Q S I}
    {N : Submodule K (Matrix Q S K)} (h : T.RestrictedExact (normalTests N))
    (eta : Q→K) (z : T.normalConductorZ N eta) (u : P→K) :
    T.betaLin (h.normalBmat eta z u)=T.maskLin eta u*z.val := by
  have he:=congrArg Subtype.val ((h.normalZeroBetaEquiv eta).apply_symm_apply (T.normalBetaProduct N eta z u))
  rw [h.normalZeroBetaEquiv_apply] at he
  exact he

def matrixRowFamilyLin : Matrix S Q K→ₗ[K](S→K)→ₗ[K](Q→K) where
  toFun A:=A.transpose.mulVecLin
  map_add' A B:=by rw [Matrix.transpose_add,Matrix.mulVecLin_add]
  map_smul' a A:=by
    ext x q
    simp [Matrix.transpose_smul,Matrix.smul_mulVec]

noncomputable def MatrixTape.RestrictedExact.normalBfamily [Nonempty P]
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N)) (eta : Q→K) :
    T.normalConductorZ N eta→ₗ[K](P→K)→ₗ[K](S→K)→ₗ[K](Q→K) where
  toFun z:=matrixRowFamilyLin.comp (h.normalBmat eta z)
  map_add' z w:=by ext u v q; simp [LinearMap.comp_apply,map_add]
  map_smul' a z:=by ext u v q; simp [LinearMap.comp_apply,map_smul]

theorem MatrixTape.RestrictedExact.normalBfamily_apply [Nonempty P]
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N)) (eta : Q→K)
    (z : T.normalConductorZ N eta) (u : P→K) (s : S→K) :
    h.normalBfamily eta z u s=Matrix.vecMul s (h.normalBmat eta z u) := by
  funext q
  exact Finset.sum_congr rfl (fun i hi=>mul_comm _ _)

theorem matrixRowFamilyLin_injective : Function.Injective (matrixRowFamilyLin (K:=K) (S:=S) (Q:=Q)) := by
  intro A B he
  apply Matrix.transpose_injective
  exact Matrix.mulVecLin_injective he

theorem MatrixTape.RestrictedExact.normalBfamily_nz [Nonempty P]
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N)) (eta : Q→K) (h1 : 1∈T.maskSpace eta)
    (hnz : ∀ u:P→K,u≠0→∀ B∈normalTests N,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (z : T.normalConductorZ N eta) (u : P→K) :
    h.normalBfamily eta z u=0→z=0∨u=0 := by
  intro he
  by_cases hu:u=0
  · exact Or.inr hu
  left
  obtain ⟨B,hB,hz⟩:=Submodule.mem_map.mp (conductor_le_of_one h1 z.property)
  have he' : h.normalBmat eta z u=0 := matrixRowFamilyLin_injective (by rw [map_zero]; change matrixRowFamilyLin (h.normalBmat eta z u)=0 at he; exact he)
  have hh:=h.normalBmat_beta eta z u
  rw [he',map_zero] at hh
  have hB0:=hnz u hu B hB.1 (fun i=>by
    change T.maskLin eta u i*T.betaLin B i=0
    rw [hz]
    exact (congrFun hh i).symm)
  apply Subtype.ext
  rw [← hz,hB0,map_zero]
  rfl

theorem MatrixTape.RestrictedExact.normalBfamily_perp [Nonempty P]
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N)) (eta : Q→K)
    (z : T.normalConductorZ N eta) (u : P→K) (s : S→K) :
    h.normalBfamily eta z u s∈(dotLin eta).ker := by
  apply LinearMap.mem_ker.mpr
  rw [h.normalBfamily_apply]
  change dotProduct eta (Matrix.vecMul s (h.normalBmat eta z u))=0
  rw [dotProduct_comm,← Matrix.dotProduct_mulVec]
  have hh : (h.normalBmat eta z u).mulVec eta=0 := (h.normalBmat_mem eta z u).2
  rw [hh,dotProduct_zero]

#print axioms MatrixTape.RestrictedExact.normalBmat_beta
#print axioms MatrixTape.RestrictedExact.normalBfamily_nz
#print axioms MatrixTape.RestrictedExact.normalBfamily_perp
end M3Foundation
