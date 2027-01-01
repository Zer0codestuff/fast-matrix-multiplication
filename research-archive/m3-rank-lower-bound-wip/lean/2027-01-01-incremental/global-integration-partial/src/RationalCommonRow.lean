import PolynomialKernelOpen
import PolynomialDenseSource
import OffDiagonalConic

/-! Polynomial native second responses, rank-one common-row with
an invertible coefficient bank on a generic open, admit a *rational*
factorization. A fixed pivot and polynomial identities suffice in
every characteristic, even if the row map is inseparable. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open MvPolynomial
variable {K σ:Type*} [Field K] [Infinite K] [Finite σ]

theorem rational_common_row_of_dense
    (B:Fin 3→Matrix (Fin 3) (Fin 3) (MvPolynomial σ K))
    (Good:(σ→K)→Prop) (hDense:PolynomiallyDense Good)
    (h:∀ eta:σ→K,Good eta→∃ (f:Fin 3→K) (L:MatThree K), f≠0∧L.det≠0∧
      ∀ u s q,eval eta (B u s q)=L s u*f q) :
    ∃ (f:Fin 3→PolyFraction σ K) (L:MatThree (PolyFraction σ K)),f≠0∧L.det≠0∧
      ∀ u s q,algebraMap (MvPolynomial σ K) (PolyFraction σ K) (B u s q)=L s u*f q := by
  let R:=MvPolynomial σ K
  let F:=PolyFraction σ K
  obtain ⟨eta,_,hη⟩:=hDense 1 one_ne_zero
  obtain ⟨f0,L0,hf0,hL0,hB⟩:=h eta hη
  obtain ⟨q0,hq0⟩:∃ q:Fin 3,f0 q≠0:=by by_contra! he;exact hf0 (funext he)
  obtain ⟨s0,u0,hsu⟩:∃ s u:Fin 3,L0 s u≠0:=by
    by_contra! he
    have hz:L0=0:=by ext s u;exact he s u
    rw [hz,Matrix.det_zero] at hL0
    exact hL0 rfl
  let a:R:=B u0 s0 q0
  have ha0:eval eta a≠0 := by rw [show a=B u0 s0 q0 from rfl,hB];exact mul_ne_zero hsu hq0
  have ha:a≠0:=fun he=>ha0 (by rw [he,map_zero])
  have haF:algebraMap R F a≠0:=fun he=>ha (IsFractionRing.injective R F (by simpa using he))
  let N:Matrix (Fin 3) (Fin 3) R:=Matrix.of fun s u=>B u s q0
  have hN:N.det≠0 := by
    intro he
    have hh:=congrArg (MvPolynomial.eval eta) he
    rw [(MvPolynomial.eval eta).map_det,map_zero] at hh
    have hmat:N.map (MvPolynomial.eval eta)=f0 q0 • L0 := by
      ext s u
      change eval eta (B u s q0)=f0 q0*L0 s u
      rw [hB,mul_comm]
    change (N.map (MvPolynomial.eval eta)).det=0 at hh
    rw [hmat,Matrix.det_smul] at hh
    exact mul_ne_zero (pow_ne_zero _ hq0) hL0 hh
  let f:Fin 3→F:=fun q=>algebraMap R F (B u0 s0 q)
  let L:MatThree F:=(algebraMap R F a)⁻¹ • N.map (algebraMap R F)
  refine ⟨f,L,?_ ,?_ ,?_⟩
  · intro he
    exact haF (congrFun he q0)
  · rw [show L=(algebraMap R F a)⁻¹ • N.map (algebraMap R F) from rfl,
      Matrix.det_smul]
    change ((algebraMap R F a)⁻¹)^Fintype.card (Fin 3) * ((algebraMap R F).mapMatrix N).det≠0
    rw [←(algebraMap R F).map_det]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero haF))
      (fun he=>hN (IsFractionRing.injective R F (by simpa using he)))
  · intro u s q
    have hminor:B u s q*a-B u s q0*B u0 s0 q=0 := by
      apply polynomial_vanish_of_dense Good hDense
      intro x hx
      obtain ⟨r,A,_,_,he⟩:=h x hx
      simp only [map_sub,map_mul,a,he]
      ring
    have he:=congrArg (algebraMap R F) hminor
    rw [map_sub,map_mul,map_mul,map_zero] at he
    have he':algebraMap R F (B u s q)*algebraMap R F a=
        algebraMap R F (B u s q0)*algebraMap R F (B u0 s0 q):=sub_eq_zero.mp he
    change algebraMap R F (B u s q)=
      ((algebraMap R F a)⁻¹*algebraMap R F (B u s q0))*algebraMap R F (B u0 s0 q)
    field_simp [haF]
    exact he'

set_option pp.fullNames true
#print axioms rational_common_row_of_dense
end M3Integration
