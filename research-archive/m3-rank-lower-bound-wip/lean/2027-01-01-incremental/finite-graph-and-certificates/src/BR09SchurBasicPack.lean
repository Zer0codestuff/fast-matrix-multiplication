import Mathlib.Tactic.FieldSimp
import BR09SchurDefsPack


/- SOURCE R09SchurBasic.lean -/
namespace M3Graph.R09
open M3MixedLaurent
variable {K:Type*} [Field K]
set_option maxHeartbeats 0
theorem entry10 (a b c x y z:K) (ha:a≠0) (hb:b≠0) (hc:c≠0):
    schurS a b c (x) (y) (z) 1 0=z:=by
  change eval ![a,b,c] ![(x),(y),(z)] (unpackPoly [33624322])=_
  norm_num [unpackPoly,unpackTerm,digit,eval,evalTerm,evalMon,Fin.prod_univ_three] <;>
    field_simp [ha,hb,hc] <;> ring
#print axioms entry10
theorem entry01 (a b c x y z:K) (ha:a≠0) (hb:b≠0) (hc:c≠0):
    schurS a b c (x) (y) (z) 0 1=z/c:=by
  change eval ![a,b,c] ![(x),(y),(z)] (unpackPoly [33616130])=_
  norm_num [unpackPoly,unpackTerm,digit,eval,evalTerm,evalMon,Fin.prod_univ_three] <;>
    field_simp [ha,hb,hc] <;> ring
#print axioms entry01
theorem entry58 (a b c x y z:K) (ha:a≠0) (hb:b≠0) (hc:c≠0):
    schurS a b c (x) (y) (z) 5 8=(c-1)/b-z:=by
  change eval ![a,b,c] ![(x),(y),(z)] (unpackPoly [69379,77570,33624323])=_
  norm_num [unpackPoly,unpackTerm,digit,eval,evalTerm,evalMon,Fin.prod_univ_three] <;>
    field_simp [ha,hb,hc] <;> ring
#print axioms entry58
theorem entry37 (a b c x y z:K) (ha:a≠0) (hb:b≠0) (hc:c≠0):
    schurS a b c (x) (y) (z) 3 7=((c-1)/b-z)/c:=by
  change eval ![a,b,c] ![(x),(y),(z)] (unpackPoly [69378,33616131,61187])=_
  norm_num [unpackPoly,unpackTerm,digit,eval,evalTerm,evalMon,Fin.prod_univ_three] <;>
    field_simp [ha,hb,hc] <;> ring
#print axioms entry37
theorem entry66 (a b c x y z:K) (ha:a≠0) (hb:b≠0) (hc:c≠0):
    schurS a b c (x) (y) (z) 6 6=x*(1-a)*(1-1/b-c*y):=by
  change eval ![a,b,c] ![(x),(y),(z)] (unpackPoly [200962,200451,2306307,200995,200482,2306338])=_
  norm_num [unpackPoly,unpackTerm,digit,eval,evalTerm,evalMon,Fin.prod_univ_three] <;>
    field_simp [ha,hb,hc] <;> ring
#print axioms entry66
end M3Graph.R09
