import SymbolicZeroStationNativeData
import ConductorFiniteInterface

/-! A zero symbolic conductor coordinate means that every native
word vanishes there after every specialization on the fixed rank
open. This avoids elaborating the whole all-low proof. -/
noncomputable section
open Classical
namespace M3Integration
open M3Foundation M3Conductor M3Atoms MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem symbolic_zero_word_literal_zero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T) (hd:P.d=3)
    (i:I) (h:symbolicZeroStationWord P hd i=0) :
    ∀ q:Fin 3,profileFirstPoly3 P hd q i=0 := by
  intro q
  apply IsFractionRing.injective (MvPolynomial (Fin 3) K) (SourceField K)
  change algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (profileFirstPoly3 P hd q i)=
    algebraMap (MvPolynomial (Fin 3) K) (SourceField K) 0
  rw [map_zero]
  exact congrFun h q

theorem symbolic_zero_word_ground_vanish
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T) (hd:P.d=3)
    (eta:Fin 3→K) (hp:eval eta P.p≠0) (i:I) (h:symbolicZeroStationWord P hd i=0):
    ∀ w∈T.conductorD eta,w i=0 := by
  have hpoly:=symbolic_zero_word_literal_zero P hd i h
  intro w hw
  rw [←profileFirstPoly3_span P hd eta hp] at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q,rfl⟩:=hx
    change eval eta (profileFirstPoly3 P hd q i)=0
    rw [hpoly q,map_zero]
  | zero => rfl
  | add x y hx hy hx' hy' => simp [hx',hy']
  | smul a x hx hx' => simp [hx']

theorem symbolic_active_transfer
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T) (hd:P.d=3)
    (eta:Fin 3→K) (hp:eval eta P.p≠0) (c:I→K) (hc:∀ i,c i≠0)
    (hd':Module.finrank K ((T.rescaleU c).conductorD eta)=3) (i:I)
    (hactive:conductorCoordinates (T.rescaleU c) eta hd' i≠0):
    symbolicZeroStationWord P hd i≠0 := by
  intro hz
  have hvan:=symbolic_zero_word_ground_vanish P hd eta hp i hz
  have hvan':∀ w∈(T.rescaleU c).conductorD eta,w i=0:=by
    intro w hw
    rw [conductorD_rescale_map T eta c hc] at hw
    obtain ⟨v,hv,rfl⟩:=hw
    change c i*c i*v i=0
    rw [hvan v hv,mul_zero]
  apply hactive
  funext j
  exact hvan' _ (Module.finBasisOfFinrankEq K ((T.rescaleU c).conductorD eta) hd' j).property

set_option pp.fullNames true
#print axioms symbolic_zero_word_literal_zero
#print axioms symbolic_zero_word_ground_vanish
#print axioms symbolic_active_transfer
end M3Integration
