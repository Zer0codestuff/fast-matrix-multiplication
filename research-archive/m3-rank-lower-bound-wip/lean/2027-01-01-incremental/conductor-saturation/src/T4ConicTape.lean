import T4ProjectiveGroups
import MaxSecondConductor
import SecondConductorPhysical

/-! Native t=4 forces the entire generic evaluation bank onto a smooth
conic. Uses full zero-beta product, generic pair projection, exact
literal V conciseness, MDS3×4 and quotient-to-Hankel classification. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem t4_second_conductor_forces_conic
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h : T.BrentExact) (eta:Fin 3→K)
    (heta:eta≠0) (hgen:MatrixPairProjectionGeneric T.V eta) (hV:∀ i,T.V i≠0)
    (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (ht:Module.finrank K (T.secondZ eta)=4) :
    ∃ A:(Fin 3→K)≃ₗ[K](Fin 3→K),∀ i,conicEquation (A.symm ((T.U i).mulVec eta))=0 := by
  classical
  let Z := T.secondZ eta
  let M := T.maskSpace eta
  let e := Module.finBasisOfFinrankEq K Z ht
  let a : I→Fin 3→K := fun i=>(T.U i).mulVec eta
  let b : I→Fin 4→K := fun i j=>(e j).val i
  have ha (i:I) : a i≠0 := by
    obtain ⟨u,hu⟩:=h1
    have he := congrFun hu i
    rw [T.maskLin_dot] at he
    intro hz
    change dotProduct u (a i)=1 at he
    simp [hz] at he
  have hA (x:Fin 3→K) : evalBank a x=T.maskLin eta x := by
    funext i
    rw [T.maskLin_dot]
    exact dotProduct_comm (a i) x
  have heval (y:Fin 4→K) : evalBank b y=(∑ j,y j•e j : Z).val := by
    funext i
    change dotProduct (b i) y=(∑ j,y j•e j : Z).val i
    simp [dotProduct,b,Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  have hB : (evalBank b).range=Z := by
    apply le_antisymm
    · rintro w ⟨y,rfl⟩
      rw [heval]
      exact (∑ j,y j•e j : Z).property
    · intro w hw
      refine ⟨e.repr ⟨w,hw⟩,?_⟩
      rw [heval,e.sum_repr]
  have hcode : dyadCode a b=productSpan M Z := by
    have hr : evalBank a=T.maskLin eta := LinearMap.ext hA
    rw [dyadCode,hr,hB] <;> rfl
  have hmax : productSpan M Z=T.zeroBetaCode eta :=
    h.secondConductor_max_product eta heta (by simp) (by simp) (by simp) h1 hnz ht
  have hd : Module.finrank K (dyadCode a b)=6 := by
    rw [hcode,hmax]
    have hh:=h.finrank_zeroBetaCode eta heta
    simp only [Fintype.card_fin] at hh
    omega
  have hfull (B:Matrix (Fin 3) (Fin 3) K) (hB:B.mulVec eta=0) : T.beta B∈dyadCode a b := by
    rw [hcode,hmax]
    exact ⟨B,hB,rfl⟩
  have hb (i:I) : b i≠0 := by
    intro he
    have hz (v:I→K) (hv:v∈productSpan M Z) : v i=0 := by
      have hZ (z:I→K) (hz:z∈Z) : z i=0 := by
        rw [← hB] at hz
        obtain ⟨y,rfl⟩:=hz
        change dotProduct (b i) y=0
        simp [he]
      have hle : productSpan M Z≤(LinearMap.proj i).ker := by
        apply Submodule.span_le.mpr
        rintro w ⟨m,hm,z,hz,rfl⟩
        change m i*z i=0
        rw [hZ z hz,mul_zero]
      exact hle hv
    obtain ⟨B,hB,hBi⟩ := h.generic_projected_V_nonzero eta hgen i (hV i)
    have hh := hfull B hB
    rw [hcode] at hh
    exact hBi (hz (T.beta B) hh)
  have hzero (x:Fin 3→K) (y:Fin 4→K) (hx:x≠0) (hy:y≠0) : evalBank a x*evalBank b y≠0 := by
    intro he
    have hz : evalBank b y∈Z := by rw [← hB]; exact ⟨y,rfl⟩
    have hZ : evalBank b y∈T.zeroBetaCode eta := conductor_le_of_one h1 hz
    obtain ⟨B,hB,hβ⟩ := hZ
    rw [hA,← hβ] at he
    have hB0 := hnz x hx B (fun i=>congrFun he i)
    have hh : evalBank b y=0 := by rw [← hβ,hB0,map_zero]
    have he' : (∑ j,y j•e j : Z)=0 := by apply Subtype.ext; rwa [← heval]
    have hyy := congrArg e.repr he'
    apply hy
    funext j
    have hj := congrArg (fun z : Fin 4 →₀ K=>z j) hyy
    simpa [map_sum,map_smul,Finsupp.single_apply] using hj
  exact t4_grouped_bank_conic h eta hgen hV a b ha hb hd hzero hfull

theorem second_conductor_not_four_of_no_conic
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h : T.BrentExact) (eta:Fin 3→K)
    (heta:eta≠0) (hgen:MatrixPairProjectionGeneric T.V eta) (hV:∀ i,T.V i≠0)
    (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hno:∀ A:(Fin 3→K)≃ₗ[K](Fin 3→K),∃ i,conicEquation (A.symm ((T.U i).mulVec eta))≠0) :
    Module.finrank K (T.secondZ eta)≤3 := by
  have ht := h.secondConductor_bound eta heta (by simp) (by simp) (by simp) h1 hnz
  change Module.finrank K (T.secondZ eta)≤4 at ht
  by_contra! hh
  have ht4 : Module.finrank K (T.secondZ eta)=4 := by omega
  obtain ⟨A,hA⟩ := t4_second_conductor_forces_conic h eta heta hgen hV h1 hnz ht4
  obtain ⟨i,hi⟩ := hno A
  exact hi (hA i)

#print axioms t4_second_conductor_forces_conic
#print axioms second_conductor_not_four_of_no_conic
end M3Integration
