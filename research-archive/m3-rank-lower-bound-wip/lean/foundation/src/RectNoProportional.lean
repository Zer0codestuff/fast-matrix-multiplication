import RectHyperplane
/-! Exact length-15 narrow coefficients are nonzero and no two are
proportional, by the native hyperplane-14 bound. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty P] [Nonempty Q] [Nonempty S]

theorem rect_W_nonzero {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=3) (hs : Fintype.card S=2)
    (hl : Fintype.card I≤15) (i : I) : T.W i≠0 := by
  classical
  intro he
  let G := Finset.univ.erase i
  have hG := h.onFinset G (by
    intro j hj p q q' s s' p'
    have hh : j=i := by simpa [G] using hj
    subst j
    simp [he])
  have hh := hG.rotate.rect323_allFields hq hs hp
  rw [Fintype.card_coe,show G.card=Fintype.card I-1 by simp [G]] at hh
  omega

def gammaForm (T : MatrixTape K P Q S I) (i : I) :
    Matrix P S K →ₗ[K] K := (LinearMap.proj i).comp T.gammaLin

theorem gammaForm_nonzero (T : MatrixTape K P Q S I) (i : I) (hi : T.W i≠0) :
    gammaForm T i≠0 := by
  classical
  intro he
  apply hi
  ext s p
  have hh := LinearMap.congr_fun he (Matrix.vecMulVec (Pi.single p (1 : K)) (Pi.single s (1 : K)))
  change T.gamma (Matrix.vecMulVec (Pi.single p (1 : K)) (Pi.single s (1 : K))) i=0 at hh
  simpa [MatrixTape.gamma,Matrix.vecMulVec_apply,Pi.single_apply,ite_mul,mul_ite] using hh

theorem gammaForm_prop (T : MatrixTape K P Q S I) (i j : I) (c : K)
    (he : T.W j=c • T.W i) : gammaForm T j=c • gammaForm T i := by
  apply LinearMap.ext
  intro C
  change T.gamma C j=c*T.gamma C i
  simp only [MatrixTape.gamma,he,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  congr 1
  funext p
  congr 1
  funext s
  ring

theorem rect_W_no_proportional {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=3) (hs : Fintype.card S=2)
    (hl : Fintype.card I≤15) (i j : I) (hij : i≠j) (c : K) :
    T.W j≠c • T.W i := by
  classical
  intro he
  let E := (gammaForm T i).ker
  let G := (Finset.univ.erase i).erase j
  have hfi := gammaForm_nonzero T i (rect_W_nonzero h hp hq hs hl i)
  have hE : Module.finrank K E=5 := by
    have hh := nonzeroForm_ker_finrank (gammaForm T i) hfi
    rw [Module.finrank_matrix,Module.finrank_self,mul_one,hp,hs] at hh
    change Module.finrank K E+1=6 at hh
    omega
  have hsup : supported T G E := by
    intro C hC k hk
    have h0 := LinearMap.mem_ker.mp hC
    by_cases hki : k=i
    · subst k; exact h0
    · have hkj : k=j := by
        by_contra hne
        exact hk (by simp [G,hki,hne])
      subst k
      have hh := LinearMap.congr_fun (gammaForm_prop T i j c he) C
      change T.gamma C j=c*gammaForm T i C at hh
      rw [h0,mul_zero] at hh
      exact hh
  have hh := rect_hyperplane14 h hp hq hs G E hsup hE
  have hGc : G.card=Fintype.card I-2 := by
    simp [G,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ j⟩)]
    omega
  omega

#print axioms rect_W_nonzero
#print axioms rect_W_no_proportional
end M3Native
