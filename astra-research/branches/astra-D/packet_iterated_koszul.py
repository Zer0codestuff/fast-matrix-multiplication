"""Mixed-valuation Koszul lower bounds on the early cross-packet unions."""
import math,json
from itertools import product,combinations
from fractions import Fraction
from pathlib import Path
import numpy as np
from verify_tensor import read
from invariant_gauge import val3,norm
from packet_smith_barrier import elementary
def lift_projection(V):
    B={};P=[]
    for f in V:
        r={i:z%3 for i,z in f if z%3}
        for p,R in B.items():
            w=r.get(p,0)
            if w:
                for i,x in R.items():
                    y=(r.get(i,0)-w*x)%3
                    if y:r[i]=y
                    else:r.pop(i,None)
        if r:
            p=min(r);w=r[p]
            B[p]={i:x*w%3 for i,x in r.items()}
            P.append(p)
    # Each entry records an actual Z_3-linear projection lifted via integral row ops.
    ans=[]
    for f in V:
        F=dict(f);z=[]
        for j,p in enumerate(P):
            x=F.get(p,0)-sum(B[u].get(p,0)*z[i] for i,u in enumerate(P[:j]))
            z.append(x%9)
        ans.append(z)
    return ans
def kosz(T,dims,j,p):
    d=dims[j];b,c=(j+1)%3,(j+2)%3
    I=list(combinations(range(d),p))
    J={a:i for i,a in enumerate(combinations(range(d),p+1))}
    op={a:[] for a in range(d)}
    for k,I0 in enumerate(I):
        for a in range(d):
            if a in I0:continue
            t=tuple(sorted((a,*I0)));sgn=(-1)**sum(q<a for q in I0)
            op[a].append((J[t],k,sgn))
    M=np.zeros((len(J)*dims[c],len(I)*dims[b]),np.int16)
    for r in product(*(range(d) for d in dims)):
        v=T[r]
        if v:
            for i,k,s in op[r[j]]:
                M[i*dims[c]+r[c],k*dims[b]+r[b]]=(s*v)%9
    d2=elementary(M,9,3)
    assert np.all(M[d2:]%3==0)
    d1=elementary(M[d2:]//3,3,3)
    b=math.comb(d-1,p)
    return dict(axis=j,wedge=p,shape=list(M.shape),blocks=[d2,d1],rank_atom=b,dirty=math.ceil((d2+d1)/b),deficit=math.ceil((2*d2+d1)/b))
F=Path('../astra-A/FMM-A36-target-first-scheme.json');shape,T,_,_,h=read(F);T=[norm(a,w) for w,*a in T]
Q0=[65,117,147,306];seq=[Q0, Q0+[287],Q0+[287,270],Q0+[287,270,71],
    Q0+[287,270,71,10,83,85,159,304],Q0+[287,270,71,10,83,85,159,304,41,168,271]]
out=[]
for ids in seq:
    chart=[lift_projection([T[j][1][i] for j in ids]) for i in range(3)]
    d=[len(x[0]) for x in chart]
    H=np.zeros(d,dtype=np.int16)
    for k,j in enumerate(ids):
        w=T[j][0]
        if val3(w)>=0:continue
        assert (9*w).denominator==1
        H+=(int(9*w)%9)*np.einsum('i,j,k->ijk',*(np.asarray(Q[k],dtype=np.int16) for Q in chart))%9
    H%=9;keep=[]
    for axis,n in enumerate(d):
        for p in range(n):
            nc=math.comb(n,p)*d[(axis+1)%3];nr=math.comb(n,p+1)*d[(axis+2)%3]
            if nc*nr>180000 or p>4:continue
            keep.append(kosz(H,d,axis,p))
    old=[sum(val3(T[j][0])<0 for j in ids),-sum(min(0,val3(T[j][0])) for j in ids)]
    lb=[max(q[k] for q in keep) for k in ('dirty','deficit')];assert all(x<=y for x,y in zip(lb,old))
    R=dict(packet=ids,dims=d,old=old,lower=lb,best=[q for q in keep if q['dirty']==lb[0] or q['deficit']==lb[1]])
    out.append(R);print('packet',ids,'dims',d,'old',old,'LB',lb,flush=True)
Path('packet_iterated_koszul_result.json').write_text(json.dumps(dict(sha=h,rows=out),indent=2)+'\n')
