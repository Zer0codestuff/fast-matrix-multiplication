import Mathlib.Tactic.FieldSimp
import BR09SchurDefsPack


/- SOURCE R09SchurEntry46X0.lean -/
namespace M3Graph.R09
open M3MixedLaurent
variable {K:Type*} [Field K]
set_option maxHeartbeats 0
theorem entry46_x0 (a b c y z:K) (ha:a≠0) (hb:b≠0) (hc:c≠0):
    schurS a b c (0) (y) (z) 4 6=(1-a)*c*y*(b+(b-1)*c-b*c^2*y):=by
  change eval ![a,b,c] ![(0),(y),(z)] (unpackPoly [2175779,209187,2183971,2183458,4289314,2315043,209698,201474,200965,2306819,200450,2306306,2307330,2175746,200994,200483,2306339,2315522,4420867,341251,340738,2446594,2183938,2183427,4289283,209667,209154])=_
  norm_num [unpackPoly,unpackTerm,digit,eval,evalTerm,evalMon,Fin.prod_univ_three] <;>
    field_simp [ha,hb,hc] <;> ring
#print axioms entry46_x0
end M3Graph.R09
