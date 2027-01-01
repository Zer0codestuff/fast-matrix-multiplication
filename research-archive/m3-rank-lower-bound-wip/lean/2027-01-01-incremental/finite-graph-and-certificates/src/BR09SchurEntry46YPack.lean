import Mathlib.Tactic.FieldSimp
import BR09SchurDefsPack


/- SOURCE R09SchurEntry46Y.lean -/
namespace M3Graph.R09
open M3MixedLaurent
variable {K:Type*} [Field K]
set_option maxHeartbeats 0
theorem entry46_y (a b c x z:K) (ha:a≠0) (hb:b≠0) (hc:c≠0):
    schurS a b c (x) ((b-1)/(b*c)) (z) 4 6=(b-1)*(b*x-a+1):=by
  change eval ![a,b,c] ![(x),((b-1)/(b*c)),(z)] (unpackPoly [2175779,209187,2183971,2183458,4289314,2315043,209698,201474,200965,2306819,200450,2306306,2307330,2175746,200994,200483,2306339,2315522,4420867,341251,340738,2446594,2183938,2183427,4289283,209667,209154])=_
  norm_num [unpackPoly,unpackTerm,digit,eval,evalTerm,evalMon,Fin.prod_univ_three] <;>
    field_simp [ha,hb,hc] <;> ring
#print axioms entry46_y
end M3Graph.R09
