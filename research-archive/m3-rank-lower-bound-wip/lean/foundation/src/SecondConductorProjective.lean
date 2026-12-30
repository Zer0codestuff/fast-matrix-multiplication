import RectConductorWindow
import NativeFourSupport
/-! The width-two second-conductor word gives an invertible physical
linear factor. No joint-symmetrizer classification is needed. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty P] [Nonempty Q] [Nonempty S] [DecidableEq P] [DecidableEq S]

theorem perp_span {eta f : Q→K} (hq : Fintype.card Q=2)
    (heta : eta≠0) (hf : f≠0) (hdot : dotProduct f eta=0) :
    (dotLin eta).ker=K ∙ f := by
  have hform : dotLin eta≠0 := fun he => heta (dotLin_injective (by simpa using he))
  have hd := nonzeroForm_ker_finrank (dotLin eta) hform
  rw [Module.finrank_fintype_fun_eq_card,hq] at hd
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    apply LinearMap.mem_ker.mpr
    change dotProduct eta f=0
    simpa [dotProduct_comm] using hdot
  · rw [finrank_span_singleton hf]; omega

theorem factor_perp_matrix (B : Matrix S Q K) (eta f : Q→K)
    (hq : Fintype.card Q=2) (heta : eta≠0) (hf : f≠0) (hdot : dotProduct f eta=0)
    (hB : B.mulVec eta=0) (q₀ : Q) (hfq : f q₀≠0) :
    B=Matrix.vecMulVec (fun s => B s q₀/f q₀) f := by
  classical
  ext s q
  have hm : (fun q=>B s q)∈(dotLin eta).ker := by
    apply LinearMap.mem_ker.mpr
    change dotProduct eta (fun q=>B s q)=0
    rw [dotProduct_comm]
    exact congrFun hB s
  rw [perp_span hq heta hf hdot] at hm
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
  have he := congrFun ha q₀
  change a*f q₀=B s q₀ at he
  have hq' := congrFun ha q
  change a*f q=B s q at hq'
  change B s q=(B s q₀/f q₀)*f q
  rw [← he, mul_div_cancel_right₀ _ hfq, hq']

/-- The second-conductor factor is obtained by exact coefficient
injectivity and native width-two row annihilation. -/
theorem MatrixTape.BrentExact.second_conductor_factor
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=2) (hs : Fintype.card S=3)
    (eta f : Q→K) (heta : eta≠0) (hf : f≠0) (hdot : dotProduct f eta=0)
    (h1 : 1∈T.maskSpace eta)
    (hnz : ∀ u : P→K,u≠0→∀ B : Matrix S Q K,
       (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (z : I→K) (hz : z∈T.conductorZ eta) (hz0 : z≠0) :
    ∃ (L : Matrix S P K) (R : Matrix P S K), L*R=1 ∧ R*L=1 ∧
      ∀ u i,T.beta (Matrix.vecMulVec (L.mulVec u) f) i=T.maskLin eta u i*z i := by
  classical
  have hrep (u : P→K) : ∃ B : Matrix S Q K,B.mulVec eta=0 ∧
      T.betaLin B=T.maskLin eta u*z := by
    have hmem : T.maskLin eta u*z∈T.zeroBetaCode eta := hz _ ⟨u,rfl⟩
    obtain ⟨B,hB,hβ⟩ := Submodule.mem_map.mp hmem
    exact ⟨B,hB,hβ⟩
  choose B hB hβ using hrep
  let BL : (P→K)→ₗ[K] Matrix S Q K :=
    { toFun := B
      map_add' := by
        intro u v; apply h.betaLin_injective
        rw [map_add,hβ,hβ,hβ,map_add,add_mul]
      map_smul' := by
        intro a u; apply h.betaLin_injective
        rw [map_smul,hβ,hβ,map_smul]
        funext i; simp [Pi.mul_apply,Pi.smul_apply,mul_assoc] }
  obtain ⟨q₀,hfq⟩ := exists_nonzero_coord hf
  let LL : Matrix S Q K→ₗ[K] (S→K) :=
    { toFun := fun B s=>B s q₀/f q₀
      map_add' := by intro A B; funext s; simp [Matrix.add_apply,add_div]
      map_smul' := by intro a B; funext s; simp [Matrix.smul_apply,smul_eq_mul,mul_div_assoc] }
  let F := LL.comp BL
  have hfact (u : P→K) : B u=Matrix.vecMulVec (F u) f := factor_perp_matrix (B u) eta f hq heta hf hdot (hB u) q₀ hfq
  have hZB : z∈T.zeroBetaCode eta := conductor_le_of_one h1 hz
  obtain ⟨B₀,hB₀,hzB⟩ := Submodule.mem_map.mp hZB
  have hF : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro u hu
    change u=0
    have hFu : F u=0 := hu
    have hBu : B u=0 := by rw [hfact,hFu]; ext s q; simp [Matrix.vecMulVec_apply]
    by_contra hu0
    have hh := hβ u
    rw [hBu,map_zero] at hh
    have hprod (i : I) : T.maskLin eta u i*T.beta B₀ i=0 := by
      rw [show T.beta B₀ i=z i from congrFun hzB i]
      exact (congrFun hh i).symm
    have hB₀z := hnz u hu0 B₀ hprod
    exact hz0 (by rw [← hzB,hB₀z,map_zero])
  have hFsurj : Function.Surjective F := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F) (by rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,hp,hs])).mp hF
  let E := LinearEquiv.ofBijective F ⟨hF,hFsurj⟩
  let L := F.toMatrix'
  let R := E.symm.toLinearMap.toMatrix'
  have hLR : L*R=1 := by
    change F.toMatrix' * E.symm.toLinearMap.toMatrix'=1
    rw [← LinearMap.toMatrix'_comp]
    have he : F.comp E.symm.toLinearMap=LinearMap.id := by apply LinearMap.ext; intro x; exact E.apply_symm_apply x
    rw [he,LinearMap.toMatrix'_id]
  have hRL : R*L=1 := by
    change E.symm.toLinearMap.toMatrix' * F.toMatrix'=1
    rw [← LinearMap.toMatrix'_comp]
    have he : E.symm.toLinearMap.comp F=LinearMap.id := by apply LinearMap.ext; intro x; exact E.symm_apply_apply x
    rw [he,LinearMap.toMatrix'_id]
  refine ⟨L,R,hLR,hRL,fun u i => ?_⟩
  change T.beta (Matrix.vecMulVec (F.toMatrix'.mulVec u) f) i=_
  rw [LinearMap.toMatrix'_mulVec,← hfact]
  exact congrFun (hβ u) i

#print axioms perp_span
#print axioms factor_perp_matrix
#print axioms MatrixTape.BrentExact.second_conductor_factor
end M3Foundation
