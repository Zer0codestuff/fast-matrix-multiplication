import OneMiss222Geometry
import OneMiss222Setup
import SingleSaturationOneFull

open scoped Matrix BigOperators
namespace M3Single222
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3Low223
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

namespace OneMiss222Data
theorem companion_impossible {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (D:M3Single222.OneMiss222Data (K:=K) (I:=I) T) (h:T.BrentExact) (hI:Fintype.card I=21)
    (J H:Finset I) (hJ:D.I₆⊆J) (w:Fin 3→K) (hw:w≠0)
    (h8:H.card=8) (hdisj:Disjoint H J) (hplane:∀i∈H,wRow T.rotate w i=0)
    (hC:D.toOneMiss222Stations.C⊆H):False:=by
  apply companion_one_full_generic h hI J H w hw h8 hdisj hplane D.toOneMiss222Stations.q D.toOneMiss222Stations.p D.toOneMiss222Stations.t D.toOneMiss222Stations.b
    D.toOneMiss222Stations.qNZ D.toOneMiss222Stations.pNZ D.toOneMiss222Stations.tNZ D.toOneMiss222Stations.bNZ D.toOneMiss222Stations.A3 D.toOneMiss222Stations.B3
  · rw [D.toOneMiss222Stations.Aeq,D.toOneMiss222Stations.Aeq];exact D.toOneMiss222Stations.Adisjoint
  · rw [D.toOneMiss222Stations.Beq,D.toOneMiss222Stations.Beq];exact D.toOneMiss222Stations.Bdisjoint
  · rw [D.toOneMiss222Stations.Beq];exact D.missed.trans hJ
  · rw [D.toOneMiss222Stations.Beq]
    obtain ⟨i,hi⟩:=D.otherHit
    exact ⟨i,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).2,hC (Finset.mem_inter.mp hi).1⟩⟩
  · intro j;rw [D.toOneMiss222Stations.Aeq]
    obtain ⟨i,hi⟩:=D.Ameet j
    exact ⟨i,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1,hJ (Finset.mem_inter.mp hi).2⟩⟩
  · intro G hG;rw [D.toOneMiss222Stations.Aeq,D.toOneMiss222Stations.Aeq];exact D.toOneMiss222Stations.Acover G hG


end OneMiss222Data
#print axioms OneMiss222Data.companion_impossible
end M3Single222
