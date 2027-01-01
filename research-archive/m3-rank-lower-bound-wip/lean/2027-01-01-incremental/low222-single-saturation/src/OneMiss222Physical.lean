import OneMiss222Reindex
import OneMiss222IncidenceSetup
import Mathlib.Tactic.Tauto

open scoped Matrix BigOperators
namespace M3Single222
open M3Graph M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3Integration M3High222 M3Weighted233 M3Low223 M3OneMiss M3Twin
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
theorem one_miss222_numbering_impossible {T:Tape} (N:PhysicalNumbering T ns222)
    (h:T.IsMinimal) (hI:Fintype.card I=21)
    (k d:Nat) (hk:k<3) (hd:d<3) (hkd:k≠d)
    (Q:OneMissGraph222 N.family.graph k d):False:=by
  classical
  let C:=HighFrame.ofNumbering N h k d hk hd hkd
  let fr:=C.fr
  let F:=N.family
  let S:=fr.T
  obtain ⟨P,hAm,hBm,hCm,hAnn,hOtherHit⟩:=one_miss222_frame_stations C hI Q
  obtain ⟨D⟩:=one_miss222_incidence_data Q P hAm hBm hCm hAnn hOtherHit
  exact one_miss222_any_index_impossible fr.minimal.1 hI D

theorem physical7_6_6_impossible {T:Tape} (N:PhysicalNumbering T ns222) (h:T.IsMinimal)
    (hI:Fintype.card I≤21) (hg:N.family.graph=⟨7,6,6⟩):False:=by
  have hI21:Fintype.card I=21:=by have ht:=h.1.length_ge_twenty_one;omega
  exact one_miss222_numbering_impossible N h hI21 2 0 (by decide) (by decide) (by decide)
    (hg.symm ▸ missGraph7)

theorem physical15_6_6_impossible {T:Tape} (N:PhysicalNumbering T ns222) (h:T.IsMinimal)
    (hI:Fintype.card I≤21) (hg:N.family.graph=⟨15,6,6⟩):False:=by
  have hI21:Fintype.card I=21:=by have ht:=h.1.length_ge_twenty_one;omega
  exact one_miss222_numbering_impossible N h hI21 2 0 (by decide) (by decide) (by decide)
    (hg.symm ▸ missGraph15)

theorem physical11_7_6_impossible {T:Tape} (N:PhysicalNumbering T ns222) (h:T.IsMinimal)
    (hI:Fintype.card I≤21) (hg:N.family.graph=⟨11,7,6⟩):False:=by
  have hI21:Fintype.card I=21:=by have ht:=h.1.length_ge_twenty_one;omega
  exact one_miss222_numbering_impossible N h hI21 0 1 (by decide) (by decide) (by decide)
    (hg.symm ▸ missGraph11)

#print axioms one_miss222_numbering_impossible
#print axioms physical7_6_6_impossible
#print axioms physical15_6_6_impossible
#print axioms physical11_7_6_impossible
end M3Single222
