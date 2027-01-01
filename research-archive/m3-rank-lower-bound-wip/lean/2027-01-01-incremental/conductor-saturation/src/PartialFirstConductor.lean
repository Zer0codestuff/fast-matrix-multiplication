import TwoConductorsM3
import SecondConductorPhysical
import WeakPointCap
/-! Two full-support mask words have at least three units of partial
first conductor, by native orthogonality and an exact diagonal change. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native
variable {K I : Type*} [Field K] [Fintype I]

def partialFirstCond (N:Submodule K (I→K)) (m n:I→K) : Submodule K (I→K) :=
    N.comap (diagMul m)⊓N.comap (diagMul n)

theorem diagMul_injective_of_full_support (m:I→K) (hm:∀ i,m i≠0) : Function.Injective (diagMul m) := by
  intro x y he
  funext i
  exact mul_left_cancel₀ (hm i) (congrFun he i)

theorem partialFirstCond_map (N:Submodule K (I→K)) (m n:I→K)
    (hm:∀ i,m i≠0) (hn:∀ i,n i≠0) :
    (partialFirstCond N m n).map (diagMul (m*n))=N.map (diagMul m)⊓N.map (diagMul n) := by
  apply le_antisymm
  · rintro w ⟨d,hd,rfl⟩
    refine ⟨⟨n*d,hd.2,?_⟩,⟨m*d,hd.1,?_⟩⟩ <;> funext i <;> simp [diagMul,Pi.mul_apply,mul_assoc,mul_comm,mul_left_comm]
  · intro w hw
    obtain ⟨x,hx,hx'⟩:=hw.1
    obtain ⟨y,hy,hy'⟩:=hw.2
    let d:I→K:=fun i=>w i/(m i*n i)
    have he : m*d=y := by
      funext i
      have hh := congrFun hy' i
      change n i*y i=w i at hh
      change m i*(w i/(m i*n i))=y i
      field_simp [hm i,hn i] <;> linear_combination hh.symm
    have he' : n*d=x := by
      funext i
      have hh := congrFun hx' i
      change m i*x i=w i at hh
      change n i*(w i/(m i*n i))=x i
      field_simp [hm i,hn i] <;> linear_combination hh.symm
    have hd : d∈partialFirstCond N m n := by
      constructor
      · change m*d∈N
        rw [he];exact hy
      · change n*d∈N
        rw [he'];exact hx
    refine ⟨d,hd,?_⟩
    funext i
    change (m i*n i)*(w i/(m i*n i))=w i
    field_simp [hm i,hn i]

theorem MatrixTape.BrentExact.partialFirstCond_dim_ge_three
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I=21) (eta:Fin 3→K) (heta:eta≠0)
    (m n:I→K) (hm:m∈T.maskSpace eta) (hn:n∈T.maskSpace eta)
    (hm0:∀ i,m i≠0) (hn0:∀ i,n i≠0) :
    3≤Module.finrank K (partialFirstCond T.testCode m n) := by
  let N:=T.testCode
  let B:=T.zeroBetaCode eta
  let L:=laneAnnihilator B
  let A:=N.map (diagMul m)
  let C:=N.map (diagMul n)
  have hN:Module.finrank K N=9 := by simpa [N] using h.finrank_testCode
  have hB:Module.finrank K B=6 := by
    have he:=h.finrank_zeroBetaCode eta heta
    simp only [Fintype.card_fin] at he
    change Module.finrank K B+3=3*3 at he
    omega
  have hL:=laneAnnihilator_finrank B
  change Module.finrank K L+Module.finrank K B=Fintype.card I at hL
  rw [hB,hI] at hL
  have hcap (v:I→K) (hv:v∈T.maskSpace eta):N.map (diagMul v)≤L := by
    rintro w ⟨z,hz,rfl⟩
    apply (Submodule.mem_dualAnnihilator (dotLin (diagMul v z))).mpr
    intro b hb
    have hh:=h.zeroBeta_orth eta z hz b hb v hv
    change dotProduct z (v*b)=0 at hh
    change dotProduct (v*z) b=0
    simpa [dotProduct,Pi.mul_apply,mul_comm,mul_left_comm,mul_assoc] using hh
  have hS:A⊔C≤L:=sup_le (hcap m hm) (hcap n hn)
  have hdimS:=Submodule.finrank_mono hS
  have hdimA:Module.finrank K A=9 :=
    ((Submodule.equivMapOfInjective _ (diagMul_injective_of_full_support m hm0) N).finrank_eq.symm).trans hN
  have hdimC:Module.finrank K C=9 :=
    ((Submodule.equivMapOfInjective _ (diagMul_injective_of_full_support n hn0) N).finrank_eq.symm).trans hN
  have hdim:=Submodule.finrank_sup_add_finrank_inf_eq A C
  rw [hdimA,hdimC] at hdim
  let D:=partialFirstCond N m n
  have hD: D.map (diagMul (m*n))=A⊓C := partialFirstCond_map N m n hm0 hn0
  have hh := (Submodule.equivMapOfInjective _ (diagMul_injective_of_full_support (m*n) (fun i=>mul_ne_zero (hm0 i) (hn0 i))) D).finrank_eq
  rw [hD] at hh
  change 3≤Module.finrank K D
  omega

#print axioms MatrixTape.BrentExact.partialFirstCond_dim_ge_three
end M3Foundation
