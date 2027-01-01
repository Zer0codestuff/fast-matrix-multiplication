import SevenCoveredSpan627
import RankFiveSliceObstruction
/-! Mixed covered selector support-five: row proportionality is excluded
directly by the already verified common-row two-test bound. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace SevenBase627
variable {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E)

theorem covered_cut_pure_row (h:S.BrentExact) (hcov:Q.M.l=E.l1∨Q.M.l=E.l2)
    (r:Vec3 K) (hr:r∉K∙Q.p)
    (hW:S.W Q.M.l=Matrix.vecMulVec P.t r)
    (i:Fin 21) (hi:i∈Q.cut) (hpure:S.W i∈pointBank Q.M.t):
    S.W i∈rowOnlyBank (K∙Q.p):=by
  have hG:Q.G=insert P.X (insert Q.M.l (Q.solo∪Q.cut)):=(Q.covered_support h hcov).1
  have hiG:i∈Q.G:=by rw [hG];exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hi))
  have hrow:S.W i∈activeV S.rotate Q.G:=Submodule.subset_span ⟨⟨i,hiG⟩,rfl⟩
  rw [Q.covered_W_span h hcov r hr hW,hW] at hrow
  exact pure_augmented_row627 Q.p r Q.M.t P.t Q.hp hr Q.M.ht P.ht
    (line_not_mem_other P.t Q.M.t P.ht Q.M.ht (Ne.symm Q.M.htline)) _ hrow hpure

end SevenBase627
#print axioms SevenBase627.covered_cut_pure_row
end M3Low627
