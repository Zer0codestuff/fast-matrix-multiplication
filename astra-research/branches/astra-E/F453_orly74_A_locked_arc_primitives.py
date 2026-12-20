"""Classify exact locked rational arcs by primitive factor motions."""
from flint import fmpq as Q,fmpq_poly as P
from F353_orly74_nonlinear_arc_all_rational_endpoints import primitive
from F258_stock_arithmetic_exact_beam import get
from F371_orly74_full_rational_arc_endpoints import polys
import json
J=json.load(open('F443-ORLY74-A-LOCKED-RATIONAL-ARCS-pure-k32.json'));q,T=get(J['source']);n=len(T);D=[len(U)for U in T[0]];R=[]
for L in J['arcs']:
 if not L.get('exact'):continue
 a=list(L['direction'])[0];P0=[P(list(map(Q,polys(U))))for U in L['numerators']];T0=[];offset=0
 for d in D:
  W=[primitive(P0[offset+e*d:offset+(e+1)*d])for e in range(n)];offset+=n*d;changed=[i for i,V in enumerate(W)if any(u.degree()>0 for u in V)];T0.append((changed,W))
 row=dict(direction=int(a),denominator=L['denominator'],A=[(i,max(w.degree()for w in T0[0][1][i]))for i in T0[0][0]],B_count=len(T0[1][0]),C=[(i,max(w.degree()for w in T0[2][1][i]))for i in T0[2][0]])
 print(row,flush=True);R.append(row)
open('F453-ORLY74-A-LOCKED-ARC-PRIMITIVES.json','w').write(json.dumps(R,separators=(',',':'))+'\n')
