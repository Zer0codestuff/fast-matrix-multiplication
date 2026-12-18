"""Principal part of the seven-term bridged packet; ordinary residue rank tests."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import contextlib,io,json,sys
D=Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()):
 import packet_287_270_construct as X
 from packet_six_tangent_rank import flatten,echelon,span1,projective,is1
A=D.parent/'astra-A';sys.path.insert(0,str(A))
from fmm_a26_integral_smith_basis import smith
case=X.case
F0=[f for w,f in X.final]
D=(49,63,63)
row=[]
weights=[w for w,_ in X.final]
for j,n in enumerate(D):
    V=[dict(f[j]) for f in F0]
    s,B,C=smith([[v.get(i,0) for v in V] for i in range(n)])
    data=[[s[i]*c[j] for i,c in enumerate(C)] for j in range(len(V))]
    row.append(data)
dims=[len(v[0]) for v in row]
r3={}
for t in product(*(range(d) for d in dims)):
    r3[t]=sum(int(3*w)*row[0][i][t[0]]*row[1][i][t[1]]*row[2][i][t[2]] for i,w in enumerate(weights))%3
out=[]
for ax in range(3):
    R=echelon(flatten(r3,ax,dims))
    rank=len(R); n,m=dims[(ax+1)%3],dims[(ax+2)%3]
    if rank<=7:
        r,l=span1(R,n,m);s=dict(rank1_span=r,rank1_lines=l)
    else:s={}
    out.append(dict(axis=ax,rank=rank,**s,dims=[n,m],R=R))
print(dims,[(r['rank'],r.get('rank1_span'),r.get('rank1_lines')) for r in out])
Path('packet_7_residue_result.json').write_text(json.dumps(dict(dims=dims,packet=case,rows=out),indent=2)+'\n')
