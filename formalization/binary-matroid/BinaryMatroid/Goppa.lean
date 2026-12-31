module

public import BinaryMatroid.Supply
public import PaperLib.FieldTheory.FunctionField.GoppaCode
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic

/-! A one-point Goppa code has good Schur square at the required rate. -/
@[expose] public section
noncomputable section
namespace BinaryMatroid.Goppa
open TauCeti TauCeti.Divisor TauCeti.AlgebraicGeometry Module

variable {K E : Type} [Field K] [Field E] [Algebra K E] {m : ℕ}
    {P : Fin m → Place K E} (hp : ∀ i, (P i).degree = 1)
    {G : Divisor K E} (hg : ∀ i, G.coeff (P i) = 0)

theorem product :
    SquareCode.square (goppaEvalCode hp hg) ≤
      goppaEvalCode hp (G := G+G) (fun i => by rw [WeilDivisor.coeff_add,hg,zero_add]) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,hv,w,hw,rfl⟩
  obtain ⟨f,rfl⟩ := mem_goppaEvalCode_iff.mp hv
  obtain ⟨g,rfl⟩ := mem_goppaEvalCode_iff.mp hw
  refine mem_goppaEvalCode_iff.mpr ⟨⟨f.val*g.val,
    mul_mem_riemannRochSpace_add f.property g.property⟩,?_⟩
  funext i
  simp only [Pi.mul_apply,goppaEvalLinearMap_apply]
  rw [← map_mul]
  rfl

theorem square_distance (hE : TauCeti.IsFunctionField K E) (hi : Function.Injective P)
    {k : ℕ} (hk : 2 * Divisor.degree G + k < (m:ℤ)) :
    SquareCode.Far (SquareCode.square (goppaEvalCode hp hg)) k := by
  classical
  intro S hs v hv hz
  by_contra hn
  have he := sub_degree_le_hammingNorm_of_mem_goppaEvalCode hE hi hp _
    (product hp hg hv) hn
  rw [Fintype.card_fin,Divisor.degree_add] at he
  have hcard : hammingNorm v ≤ S.ncard := by
    change (Finset.univ.filter fun i => v i ≠ 0).card ≤ S.ncard
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_
    intro i h
    exact Classical.byContradiction fun h' => (Finset.mem_filter.mp h).2 (hz i h')
  omega

include hp in
theorem level (hE : TauCeti.IsFunctionField K E) (hex : IsIntegrallyClosedIn K E)
    (hi : Function.Injective P) (Q : Place K E) (hq : Q.degree = 1)
    (hne : ∀ i, P i ≠ Q) {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/32)
    (small : (genus K E : ℝ) < δ*m/4) (big : 2 ≤ δ*m) :
    ∃ k : ℕ, δ*m ≤ ((k/2 : ℕ) : ℝ) ∧ ∃ D : Submodule K (Word K m),
      1/2 - 17/4*δ ≤ (finrank K D : ℝ)/m ∧ SquareCode.Far (SquareCode.square D) k := by
  obtain ⟨_,hb,_,hc,hl,_,_,hj⟩ :=
    parameters (h := 0) hd hu small (by simpa using big)
  let a := aPole δ m
  let b := bPole δ m
  let k := a-2*genus K E+1
  let G : Divisor K E := (b:ℤ) • WeilDivisor.ofPoint Q
  have hv (i : Fin m) : G.coeff (P i) = 0 := by
    unfold G
    rw [WeilDivisor.coeff_zsmul,WeilDivisor.coeff_ofPoint_of_ne (hne i),
      mul_zero]
  have deg : Divisor.degree G = b := by
    unfold G
    rw [Divisor.degree_zsmul,Divisor.degree_ofPoint,hq,Nat.cast_one,mul_one]
  let D := goppaEvalCode hp hv
  change 2*genus K E ≤ b at hb
  change a+b+1+b < m at hc
  have dim : finrank K D = b+1-genus K E := by
    have := finrank_goppaEvalCode_of_nonspecial hE hex hi hp hv
      (by rw [deg]; omega) (by rw [deg,Fintype.card_fin]; omega)
    change (finrank K D : ℤ) = _ at this
    rw [deg] at this
    omega
  refine ⟨k,hj,D,by rw [dim]; exact hl,square_distance hp hv hE hi ?_⟩
  rw [deg]
  unfold k
  omega

end BinaryMatroid.Goppa
