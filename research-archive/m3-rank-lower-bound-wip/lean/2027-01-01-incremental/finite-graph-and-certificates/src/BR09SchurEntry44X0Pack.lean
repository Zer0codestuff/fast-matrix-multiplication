import Mathlib.Tactic.FieldSimp
import BR09SchurDefsPack


/- SOURCE R09SchurEntry44X0.lean -/
namespace M3Graph.R09
open M3MixedLaurent
variable {K:Type*} [Field K]
set_option maxHeartbeats 0
theorem entry44_x0 (a b c y z:K) (ha:a≠0) (hb:b≠0) (hc:c≠0):
    schurS a b c (0) (y) (z) 4 4=(1-a)*(b-1)*c^2*y*(b*c*y-(b-1)):=by
  change eval ![a,b,c] ![(0),(y),(z)] (unpackPoly [2315043,209700,209187,4289827,2184482,2183973,4289314,2183458,2315554,210211,2307330,201987,201478,2306821,200967,2306306,200450,2306850,201507,200996,2306339,200483,4421378,2316035,2315522,4420867,2447107,341762,341253,2446594,340738,4289794,2184451,2183940,4289283,2183427,210178,209669,209154])=_
  norm_num [unpackPoly,unpackTerm,digit,eval,evalTerm,evalMon,Fin.prod_univ_three] <;>
    field_simp [ha,hb,hc] <;> ring
#print axioms entry44_x0
end M3Graph.R09
