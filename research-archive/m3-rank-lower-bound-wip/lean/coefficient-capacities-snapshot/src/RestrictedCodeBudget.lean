import RestrictedConductor
/-! Quotient conductor dimensions on codimension at most two, with no
assumption that a residual coefficient tape is fully Brent-exact. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Native M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K] [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

def MatrixTape.normalZeroBetaCode (T : MatrixTape K P Q S I)
    (N : Submodule K (Matrix Q S K)) (eta : Q→K) : Submodule K (I→K) :=
  (normalTests N⊓(rightApply (S:=S) eta).ker).map T.betaLin

def MatrixTape.normalConductorZ (T : MatrixTape K P Q S I)
    (N : Submodule K (Matrix Q S K)) (eta : Q→K) : Submodule K (I→K) :=
  conductor (T.normalZeroBetaCode N eta) (T.maskSpace eta)

theorem MatrixTape.RestrictedExact.normal_finrank_maskSpace
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N)) (hp:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hn : 7≤Module.finrank K (normalTests N))
    (eta : Q→K) (heta : eta≠0) :
    Module.finrank K (T.maskSpace eta)=Fintype.card P := by
  obtain ⟨q0,hq0⟩ := M3Pointcap.exists_nonzero_coord heta
  have hi : Function.Injective (T.maskLin eta) := by
    intro u v he
    have he' := h.alpha_injective_codim2 hp hs hn he
    funext p
    have hh : eta q0*u p=eta q0*v p := congrFun (congrFun he' q0) p
    exact mul_left_cancel₀ hq0 hh
  exact (LinearEquiv.ofInjective _ hi).finrank_eq.symm.trans (Module.finrank_fintype_fun_eq_card K)

theorem MatrixTape.RestrictedExact.normal_finrank_testCode
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N)) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hn:7≤Module.finrank K (normalTests N)) :
    Module.finrank K T.testCode=Fintype.card P*Fintype.card S := by
  change Module.finrank K T.gammaLin.range=_
  rw [← (LinearEquiv.ofInjective _ (h.gamma_injective_codim2 hq hs hn)).finrank_eq,
    Module.finrank_matrix,Module.finrank_self,mul_one]

theorem MatrixTape.RestrictedExact.normal_finrank_zeroBetaCode [Nonempty P]
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N))
    (eta : Q→K) (heta : eta∉normalRankOneColumns N) :
    Module.finrank K (T.normalZeroBetaCode N eta)+Module.finrank K N+
      Fintype.card S=Fintype.card S*Fintype.card Q := by
  let X := normalTests N⊓(rightApply (S:=S) eta).ker
  let f := T.betaLin.domRestrict X
  have hf : Function.Injective f := by
    intro x y he
    have hx : x.val∈normalTests N := x.property.1
    have hy : y.val∈normalTests N := y.property.1
    have he' : (T.betaLin.comp (normalTests N).subtype) ⟨x.val,hx⟩ =
        (T.betaLin.comp (normalTests N).subtype) ⟨y.val,hy⟩ := he
    have he'' := h.beta_injective he'
    exact Subtype.ext (congrArg (fun z : ↥(normalTests N)=>z.val) he'')
  have hd := (LinearEquiv.ofInjective f hf).finrank_eq
  rw [show f.range=X.map T.betaLin from LinearMap.range_domRestrict X T.betaLin] at hd
  change Module.finrank K X=Module.finrank K (T.normalZeroBetaCode N eta) at hd
  have hh := normalTests_zero_finrank N eta heta
  change Module.finrank K X+Module.finrank K N+Fintype.card S=_ at hh
  omega

theorem MatrixTape.RestrictedExact.normal_zeroBeta_orth
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N)) (eta : Q→K) :
    ∀ n∈T.testCode,∀ b∈T.normalZeroBetaCode N eta,∀ m∈T.maskSpace eta,
      dotProduct n (m*b)=0 := by
  intro n hn b hb m hm
  obtain ⟨C,rfl⟩ := hn
  obtain ⟨B,hB,rfl⟩ := Submodule.mem_map.mp hb
  obtain ⟨u,rfl⟩ := hm
  have hB0 : B.mulVec eta=0 := hB.2
  have he : B*outerColumnLin eta u=0 := by
    ext s p
    change (∑ q,B s q*(eta q*u p))=0
    simp_rw [← mul_assoc,← Finset.sum_mul]
    change (B.mulVec eta) s*u p=0
    rw [hB0]; simp
  change dotProduct (T.gammaLin C) (T.alphaLin (outerColumnLin eta u)*T.betaLin B)=0
  rw [h.dot_native _ _ hB.1 _,he,map_zero]

theorem MatrixTape.RestrictedExact.normal_hopf_budget
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N)) (eta:Q→K)
    (hM : Module.finrank K (T.maskSpace eta)=3) (h1 : 1∈T.maskSpace eta)
    (hnz : ∀ u:P→K,u≠0→∀ B∈normalTests N,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hZ : T.normalConductorZ N eta≠⊥) :
    Module.finrank K (T.normalConductorZ N eta)+2≤
      Module.finrank K (T.normalZeroBetaCode N eta) := by
  let M := T.maskSpace eta
  let Z := T.normalConductorZ N eta
  have hM0 : M≠⊥ := by
    intro he
    change Module.finrank K M=3 at hM
    rw [he,finrank_bot] at hM
    omega
  have hzero : ∀ a∈M,∀ b∈Z,a≠0→b≠0→a*b≠0 := by
    intro a ha b hb ha0 hb0 he
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨B,hB,rfl⟩ := Submodule.mem_map.mp (conductor_le_of_one h1 hb)
    have hu : u≠0 := by intro he; exact ha0 (he ▸ (T.maskLin eta).map_zero)
    have hz := hnz u hu B hB.1 (fun i=>congrFun he i)
    apply hb0
    rw [hz,map_zero]
  have hhopf := productSpan_finrank_hopf M Z hM0 hZ hzero
  have hle := Submodule.finrank_mono (productSpan_conductor_le M (T.normalZeroBetaCode N eta))
  change Module.finrank K (productSpan M Z)≤_ at hle
  change Module.finrank K M=3 at hM
  change Module.finrank K Z+2≤_
  omega

theorem MatrixTape.RestrictedExact.normal_two_conductor_count
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N)) (eta : Q→K)
    (hM : Module.finrank K (T.maskSpace eta)=3) (h1 : 1∈T.maskSpace eta) :
    3*Module.finrank K T.testCode+3*Module.finrank K (T.normalZeroBetaCode N eta)≤
      Module.finrank K (T.conductorD eta)+Module.finrank K (T.normalConductorZ N eta)+2*Fintype.card I := by
  let M := T.maskSpace eta
  let B := T.normalZeroBetaCode N eta
  let C := T.testCode
  have h10 : (1:I→K)≠0 := by
    have hh := Submodule.finrank_le M
    rw [Module.finrank_fintype_fun_eq_card] at hh
    change Module.finrank K M=3 at hM
    letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    intro he
    exact one_ne_zero (congrFun he (Classical.choice ‹Nonempty I›))
  obtain ⟨x,hx,y,hy,he⟩ := span_three_of_finrank_three M h1 h10 hM
  have ho : ∀ n∈C,∀ b∈B,dotProduct n b=0∧dotProduct n (x*b)=0∧dotProduct n (y*b)=0 := by
    intro n hn b hb
    have hh := h.normal_zeroBeta_orth eta n hn b hb
    exact ⟨by simpa using hh 1 h1,hh x hx,hh y hy⟩
  have hd := two_conductor_inequality C B x y ho
  rw [tripleCond_eq_conductor_span C x y,tripleCond_eq_conductor_span B x y,← he] at hd
  exact hd

#print axioms MatrixTape.RestrictedExact.normal_finrank_zeroBetaCode
#print axioms MatrixTape.RestrictedExact.normal_hopf_budget
#print axioms MatrixTape.RestrictedExact.normal_two_conductor_count
end M3Foundation
