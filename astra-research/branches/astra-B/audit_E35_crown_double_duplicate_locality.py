"""Exact symbolic local block ledger for the weighted crown slack-three proof."""
from itertools import combinations
from pathlib import Path
import json
import sympy as s
from audit_E35_crown_duplicate_label_local_rank import wedge_kernel

g,a,b=s.symbols('g a b')
C=list(combinations(range(5),3))
P=list(combinations(range(4),2))
R=wedge_kernel(g,a,b,(0,0,0,0,1))[:,[C.index((*i,4))for i in P]]
I=s.eye(4)
z=(-1,1,-g,g)
H=s.Matrix.vstack(*[(z[i]*I[:,j]-z[j]*I[:,i]).T for i,j in P])
assert all(s.expand(u)==0 for u in R*H)
sel=[([0,1,2],[0,1,5],None,a*a*b*g),([0,2,3],[1,2,4],{a:1,b:0},None),([1,2,3],[1,2,4],{a:0,b:1},None)]
out=[]
for u,v,dt,val in sel:
 Q=(R if dt is None else R.subs(dt))[u,v]
 A=s.factor(Q.det())
 if not A:
    R0=R.subs(dt)
    u,v,A=next((u,v,s.factor(R0[list(u),list(v)].det()))for u in combinations(range(4),3) for v in combinations(range(6),3) if R0[list(u),list(v)].det())
 if val is not None:assert A==val
 else:assert bool(s.Poly(A,g).terms()) and len(s.Poly(A,g).terms())==1
 out.append([list(u),list(v),{str(k):w for k,w in (dt or {}).items()},str(A)])
print('all rows in Lambda^2 ker(-1,1,-g,g); rank3',out)
Path('B-E35-CROWN-DOUBLE-DUPLICATE-LOCAL-KERNEL.json').write_text(json.dumps(dict(g='l+p',columns=P,local_matrix=[[str(w)for w in row]for row in R.tolist()],normal=list(map(str,z)),minors=out),indent=2)+'\n')
