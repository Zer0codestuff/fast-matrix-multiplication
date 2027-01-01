import RectangularRanks
/-! Exact theorem of the first/second conductor count on the normalized
3×3 length-21 tape: d+t≥3. -/
open scoped BigOperators
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty P] [Nonempty Q] [Nonempty S]

theorem MatrixTape.BrentExact.twoConductorsM3
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P = 3) (hq : Fintype.card Q = 3)
    (hs : Fintype.card S = 3) (hI : Fintype.card I = 21)
    (eta : Q → K) (heta : eta ≠ 0) (h1 : 1 ∈ T.maskSpace eta) :
    3 ≤ Module.finrank K (T.conductorD eta) +
      Module.finrank K (conductor (T.zeroBetaCode eta) (T.maskSpace eta)) := by
  let M := T.maskSpace eta
  let N := T.testCode
  let B := T.zeroBetaCode eta
  have hm : Module.finrank K M = 3 := (h.finrank_maskSpace eta heta).trans hp
  have hn : Module.finrank K N = 9 := by simpa [N,hp,hs] using h.finrank_testCode
  have hb : Module.finrank K B = 6 := by
    have he := h.finrank_zeroBetaCode eta heta
    rw [hq,hs] at he
    change Module.finrank K B + 3 = 3*3 at he
    omega
  have h10 : (1 : I → K) ≠ 0 := by
    intro he
    letI : Nonempty I := Fintype.card_pos_iff.mp (by rw [hI]; decide)
    let i : I := Classical.choice inferInstance
    exact one_ne_zero (congrFun he i)
  obtain ⟨x,hx,y,hy,hM⟩ := span_three_of_finrank_three M h1 h10 hm
  have ho : ∀ n ∈ N, ∀ b ∈ B, dotProduct n b=0 ∧ dotProduct n (x*b)=0 ∧ dotProduct n (y*b)=0 := by
    intro n hn b hb
    have hh := h.zeroBeta_orth eta n hn b hb
    exact ⟨by simpa using hh 1 h1, hh x hx,hh y hy⟩
  have hd := two_conductor_inequality N B x y ho
  rw [tripleCond_eq_conductor_span N x y,tripleCond_eq_conductor_span B x y,← hM] at hd
  change 3 ≤ Module.finrank K (conductor N M) + Module.finrank K (conductor B M)
  omega

#print axioms MatrixTape.BrentExact.twoConductorsM3
end M3Foundation
