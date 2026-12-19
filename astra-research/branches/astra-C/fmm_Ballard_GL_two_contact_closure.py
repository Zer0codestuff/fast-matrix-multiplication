"""Find new factor contacts accessible after arbitrary GL2 on the three seed pairs."""
from sympy import Matrix
from fmm_ballard_standard_cyclic_two_fixed import seed
from itertools import product,combinations
from pathlib import Path
import argparse,json
P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
F,U=seed();terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
    for w in range(3):
        for v in uu:
            terms.append([v[(j-w)%3].tolist() for j in range(3)])
pairs=[(3,10),(4,6),(7,9)]
outside=set(range(23))-set(i for pair in pairs for i in pair)
D=[]
for h in range(3):
 planes={}
 for i,(a0,b0) in enumerate(pairs):
    W=Matrix([terms[a0][h],terms[b0][h]]).T
    if i==h:assert W.rank()==1
    else:assert W.rank()==2
    planes[i]=W[:,list(W.rref()[1])]
 p0=[]
 for i,P in planes.items():
    for k in sorted(outside):
        b=Matrix(terms[k][h]);F=P.row_join(b)
        if F.rank()==P.cols:
            alpha=P.gauss_jordan_solve(b)[0]
            print('other',h,i,k,alpha.T,flush=True)
            p0.append(dict(mode=h,plane=i,other=k,coordinates=alpha.T.tolist()[0]))
 for (i,A),(j,B) in combinations(planes.items(),2):
    H=A.row_join(-B)
    for u in H.nullspace():
        v=A*u[:A.cols,:]
        print('plane-plane',h,i,j,v.T,flush=True)
        p0.append(dict(mode=h,first=i,second=j,vertex=v.T.tolist()[0],coordinates=u.T.tolist()[0]))
 D.extend(p0)
print('extra contacts',len(D))
Path(a.out).write_text(json.dumps(D,default=str,indent=2))
