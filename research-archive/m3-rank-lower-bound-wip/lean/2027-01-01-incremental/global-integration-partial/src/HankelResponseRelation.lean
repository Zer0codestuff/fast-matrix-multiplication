import HankelSingularShift

/-! Native one-relation response bank. A linear section of the
coefficient synthesis map produces the common matrix shift.
Zero relation coordinates and coincident shifts are excluded
without choosing invertible physical sites. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open Module
variable {K J:Type*} [Field K] [IsAlgClosed K] [Fintype J] [DecidableEq J]

abbrev HankelNormalSpace (K:Type*) [Field K] [IsAlgClosed K]:=frobNormalBank (hankelBank K)

theorem singular_hankel_avoids_restricted
    (f:J→Module.Dual K (HankelNormalSpace K)) (hf:∀ j,f j≠0) :
    ∃ x:HankelNormalSpace K,x.val.det=0 ∧ ∀ j,f j x≠0 := by
  let L:=HankelNormalSpace K
  have hLift(j:J):∃ g:Module.Dual K (MatThree K),L.subtype.dualMap g=f j:=
    LinearMap.dualMap_surjective_of_injective L.subtype_injective _
  choose g hg using hLift
  have hnon(j:J):∃ N∈L,g j N≠0 := by
    have he:∃ x:L,f j x≠0 := by
      by_contra! h
      apply hf j
      ext x
      exact h x
    obtain ⟨x,hx⟩:=he
    refine ⟨x.val,x.property,?_⟩
    intro hz
    apply hx
    have hh:=congrArg (fun q:Module.Dual K L=>q x) (hg j)
    exact hh.symm.trans hz
  obtain ⟨N,hN,hdet,h⟩:=singular_hankel_normal_avoids_finite_linears g hnon
  refine ⟨⟨N,hN⟩,hdet,?_⟩
  intro j hj
  apply h j
  have hh:=congrArg (fun q:Module.Dual K L=>q ⟨N,hN⟩) (hg j)
  exact hh.trans hj

theorem hankel_native_one_relation_impossible
    (bank:(J→K)→ₗ[K] HankelNormalSpace K) (hbank:Function.Surjective bank)
    (mu:J→K) (hmu:mu≠0) (hker:bank.ker=K∙mu) (hJ:4≤Fintype.card J)
    (U V:J→MatThree K)
    (hNative:∀ X:HankelNormalSpace K,∀ p q:Fin 3,
      bank (fun j=>(V j*X.val*U j) p q)=if p=q then X else 0) : False := by
  let L:=HankelNormalSpace K
  obtain ⟨sigma,hsigma⟩:=bank.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hbank)
  have hsec(X:L):bank (sigma X)=X:=LinearMap.congr_fun hsigma X
  let A(j:J)(X:L):MatThree K:=V j*X.val*U j
  let residual(X:L)(p q:Fin 3):J→K:=
    (fun j=>A j X p q)-((if p=q then 1 else 0):K) • sigma X
  have hres(X:L)(p q:Fin 3):residual X p q∈K∙mu := by
    rw [←hker,LinearMap.mem_ker]
    change bank ((fun j=>A j X p q)-((if p=q then 1 else 0):K) • sigma X)=0
    rw [map_sub,map_smul,hsec,hNative]
    by_cases h:p=q <;> simp [h]
  obtain ⟨k,hk⟩:=M3Pointcap.exists_nonzero_coord hmu
  let Z:L→MatThree K:=fun X p q=>(mu k)⁻¹*residual X p q k
  have hA(X:L)(j:J):A j X=sigma X j • (1:MatThree K)+mu j • Z X := by
    ext p q
    obtain ⟨r,hr⟩:=Submodule.mem_span_singleton.mp (hres X p q)
    have he1:=congrFun hr k
    have he2:=congrFun hr j
    change r*mu k=residual X p q k at he1
    change r*mu j=residual X p q j at he2
    change A j X p q=sigma X j*(if p=q then 1 else 0)+mu j*((mu k)⁻¹*residual X p q k)
    rw [←he1]
    have e:(mu k)⁻¹*(r*mu k)=r:=by field_simp [hk]
    rw [e]
    change r*mu j=A j X p q-((if p=q then 1 else 0):K)*sigma X j at he2
    linear_combination -he2
  have hdiff(j:J):Pi.single j (1:K)-sigma (bank (Pi.single j 1))∈K∙mu := by
    rw [←hker,LinearMap.mem_ker,map_sub,hsec,sub_self]
  have hall(j:J):mu j≠0 := by
    intro hj
    let lambda:Module.Dual K L:={toFun X:=sigma X j,map_add' X Y:=by simp, map_smul' c X:=by simp}
    have hlam:lambda≠0 := by
      obtain ⟨r,hr⟩:=Submodule.mem_span_singleton.mp (hdiff j)
      have he:=congrFun hr j
      simp [Pi.single_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hj] at he
      intro hz
      have he':lambda (bank (Pi.single j 1))=0:=by rw [hz];rfl
      change sigma (bank (Pi.single j 1)) j=0 at he'
      rw [he'] at he
      norm_num at he
    obtain ⟨X,hdet,hf⟩:=singular_hankel_avoids_restricted (fun _:Unit=>lambda) (fun _=>hlam)
    have he:=hA X j
    rw [hj,zero_smul,add_zero] at he
    have hh:=congrArg Matrix.det he
    change (V j*X.val*U j).det=(sigma X j • (1:MatThree K)).det at hh
    rw [Matrix.det_mul,Matrix.det_mul,hdet,mul_zero,zero_mul,Matrix.det_smul,Matrix.det_one,mul_one] at hh
    have hpow:(sigma X j)^3=0:=by simpa using hh.symm
    exact hf () ((pow_eq_zero_iff (by decide:3≠0)).mp hpow)
  let lambda:J→Module.Dual K L:=fun j=>{
    toFun := fun X=>(mu j)⁻¹*sigma X j
    map_add' := by intro X Y;simp [mul_add]
    map_smul' := by intro c X;simp [Pi.smul_apply,smul_eq_mul];ring }
  have hlam:Function.Injective lambda := by
    intro j l he
    by_contra hjl
    obtain ⟨r,hr⟩:=Submodule.mem_span_singleton.mp (hdiff j)
    have hj:=congrFun hr j
    have hl:=congrFun hr l
    simp [Pi.single_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hjl,Ne.symm hjl] at hj hl
    have hh:=congrArg (fun f:Module.Dual K L=>f (bank (Pi.single j 1))) he
    change (mu j)⁻¹*sigma (bank (Pi.single j 1)) j=(mu l)⁻¹*sigma (bank (Pi.single j 1)) l at hh
    have h1:sigma (bank (Pi.single j 1)) j=1-r*mu j:=by linear_combination hj
    have h2:sigma (bank (Pi.single j 1)) l=-(r*mu l):=by linear_combination hl
    rw [h1,h2] at hh
    field_simp [hall j,hall l] at hh
    have hz:(1:K)=0:=by linear_combination hh
    exact one_ne_zero hz
  let U':J→MatThree K:=fun j=>(mu j)⁻¹ • U j
  have hResp(j:J)(X:L):V j*X.val*U' j=lambda j X • (1:MatThree K)+Z X := by
    change (V j*X.val)*((mu j)⁻¹ • U j)=_
    rw [Matrix.mul_smul,show V j*X.val*U j=A j X from rfl,hA]
    simp only [smul_add,smul_smul]
    rw [inv_mul_cancel₀ (hall j),one_smul]
    rfl
  exact hankel_normal_distinct_shift_impossible lambda hlam hJ U' V Z hResp

set_option pp.fullNames true
#print axioms singular_hankel_avoids_restricted
#print axioms hankel_native_one_relation_impossible
end M3Integration
