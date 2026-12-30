import PhysicalBound
import RectangularRanks
/-! Critical dimension window in a length-fifteen width-two rectangle.
The growth-zero exclusion (stationary pair lifting) is separate. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty P] [Nonempty Q] [Nonempty S]

def MatrixTape.conductorZ (T : MatrixTape K P Q S I) (eta : Q→K) : Submodule K (I→K) :=
  conductor (T.zeroBetaCode eta) (T.maskSpace eta)

theorem MatrixTape.BrentExact.rect_critical_window
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=2) (hs : Fintype.card S=3)
    (hr : Fintype.card I=15) (eta : Q→K) (heta : eta≠0)
    (h1 : 1∈T.maskSpace eta)
    (hnz : ∀ u : P→K,u≠0→∀ B : Matrix S Q K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0) :
    5≤Module.finrank K (T.conductorD eta) ∧
      Module.finrank K (T.conductorD eta)≤Module.finrank K (T.conductorE eta) ∧
      Module.finrank K (T.conductorE eta)≤6 ∧
      Module.finrank K (T.conductorZ eta)≤1 ∧
      6≤Module.finrank K (T.conductorD eta)+Module.finrank K (T.conductorZ eta) := by
  let M := T.maskSpace eta
  let N := T.testCode
  let B := T.zeroBetaCode eta
  have hm : Module.finrank K M=3 := (h.finrank_maskSpace eta heta).trans hp
  have hn : Module.finrank K N=9 := by simpa [N,hp,hs] using h.finrank_testCode
  have hb : Module.finrank K B=3 := by
    have he := h.finrank_zeroBetaCode eta heta
    rw [hq,hs] at he
    change Module.finrank K B+3=3*2 at he
    omega
  have h10 : (1 : I→K)≠0 := by
    have hpos : 0<Fintype.card I := by omega
    letI : Nonempty I := Fintype.card_pos_iff.mp hpos
    intro he
    exact one_ne_zero (congrFun he (Classical.choice ‹Nonempty I›))
  obtain ⟨x,hx,y,hy,hM⟩ := span_three_of_finrank_three M h1 h10 hm
  have ho : ∀ n∈N,∀ b∈B,dotProduct n b=0 ∧ dotProduct n (x*b)=0 ∧ dotProduct n (y*b)=0 := by
    intro n hn b hb
    have hh := h.zeroBeta_orth eta n hn b hb
    exact ⟨by simpa using hh 1 h1,hh x hx,hh y hy⟩
  have hd := two_conductor_inequality N B x y ho
  rw [tripleCond_eq_conductor_span N x y,tripleCond_eq_conductor_span B x y,← hM] at hd
  have hz := h.zeroBeta_conductor_hopf eta heta hp hb h1 hnz
  change Module.finrank K (T.conductorZ eta)≤1 at hz
  have hde := Submodule.finrank_mono (conductor_le_productSpan_of_one (N := N) h1)
  change Module.finrank K (T.conductorD eta)≤Module.finrank K (T.conductorE eta) at hde
  have he := h.physical_bound eta heta
  rw [hp,hq,hs,hr] at he
  change 3*3+(2-1)*Module.finrank K (T.conductorE eta)≤15 at he
  change 3*Module.finrank K N+3*Module.finrank K B≤
    Module.finrank K (T.conductorD eta)+Module.finrank K (T.conductorZ eta)+2*Fintype.card I at hd
  rw [hn,hb,hr] at hd
  exact ⟨by omega,hde,by omega,hz,by omega⟩

theorem critical_window_growth_one {d e z : ℕ} (hd : 5≤d) (hde : d≤e) (he : e≤6)
    (hz : z≤1) (hdz : 6≤d+z) (hneq : d≠e) : d=5∧e=6∧z=1 := by omega

#print axioms MatrixTape.BrentExact.rect_critical_window
#print axioms critical_window_growth_one
end M3Foundation
