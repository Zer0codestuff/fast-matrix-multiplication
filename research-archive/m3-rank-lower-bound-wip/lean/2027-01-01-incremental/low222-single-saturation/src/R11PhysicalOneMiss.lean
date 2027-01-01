import R11GraphOneMiss
import OneMiss222Physical

namespace M3Single222
open M3Graph M3Foundation
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem physical11_6_6_impossible {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:PhysicalNumbering T ns222) (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (hg:N.family.graph=⟨11,6,6⟩):False:=by
  have hI21:Fintype.card I=21:=by
    have ht:=h.1.length_ge_twenty_one
    omega
  exact one_miss222_numbering_impossible N h hI21 2 0 (by decide) (by decide) (by decide)
    (hg.symm ▸ missGraph1166)

#print axioms physical11_6_6_impossible
end M3Single222
