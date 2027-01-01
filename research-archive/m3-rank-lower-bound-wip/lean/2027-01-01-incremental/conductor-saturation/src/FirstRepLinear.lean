import SecondConductorPhysical
/-! Unique physical first-conductor representative is linear in its
input row. The map is instantiated with the actual tape, not a choice
of a new algebraic assumption. -/
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Nonempty Q]

noncomputable def MatrixTape.BrentExact.firstRepLin
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q→K) (d : T.conductorD eta) :
    (P→K)→ₗ[K] Matrix P S K := by
  let C := Classical.choose (T.exists_conductor_rep eta d.val d.property)
  have hC := Classical.choose_spec (T.exists_conductor_rep eta d.val d.property)
  have hC' (u : P→K) : T.gammaLin (C u)=T.maskLin eta u*d.val := funext (hC u)
  exact {
    toFun := C
    map_add' u v := by
      apply h.gammaLin_injective
      calc
        T.gammaLin (C (u+v))=T.maskLin eta (u+v)*d.val := hC' _
        _ = T.maskLin eta u*d.val+T.maskLin eta v*d.val := by rw [map_add,add_mul]
        _ = T.gammaLin (C u+C v) := by rw [map_add,hC',hC']
    map_smul' a u := by
      apply h.gammaLin_injective
      calc
        T.gammaLin (C (a•u))=T.maskLin eta (a•u)*d.val := hC' _
        _ = a•(T.maskLin eta u*d.val) := by
          rw [map_smul]
          ext i
          simp [Pi.smul_apply,Pi.mul_apply,smul_eq_mul,mul_assoc]
        _ = T.gammaLin (a•C u) := by rw [map_smul,hC'] }

theorem MatrixTape.BrentExact.gamma_firstRepLin
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q→K) (d : T.conductorD eta)
    (u : P→K) (i : I) : T.gamma (h.firstRepLin eta d u) i=T.maskLin eta u i*d.val i := by
  exact Classical.choose_spec (T.exists_conductor_rep eta d.val d.property) u i

#print axioms MatrixTape.BrentExact.firstRepLin
#print axioms MatrixTape.BrentExact.gamma_firstRepLin
end M3Foundation
