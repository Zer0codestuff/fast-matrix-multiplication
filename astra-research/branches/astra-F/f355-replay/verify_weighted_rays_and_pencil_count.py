from pathlib import Path
from itertools import product
from math import comb
import sys,json
sys.dont_write_bytecode=True
branch=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(branch/'f340-replay'))
from exact_pencil_utils import *

def exact(L,d):
    W=L*(d+1)-1
    S=[(i,j)for j in range(d+1)for i in range(L*(d+1-j))]
    D=len(S);assert D==L*comb(d+2,2)
    I=set(S)
    plusX=[(a+1,b)for a,b in S]
    plusY=[(a,b+1)for a,b in S]
    B=(set(plusX)|set(plusY))-I
    top=[(W+1-L*j,j)for j in range(d+1)]
    for w in range(W+2,W+L+1):
        top.extend((w-L*j,j)for j in range(1,d+1))
    assert set(top)<=B
    assert len(top)==L*d+1
    pts=[(Q(u),Q(c)*u**L)for u in range(1,W+L+2)for c in range(d+1)]
    def val(p,exps):return [p[0]**a*p[1]**b for a,b in exps]
    E=[val(p,S+top)for p in pts]
    piv=list(range(len(E)));M=[a.copy()for a in E];n=D+len(top)
    for j in range(n):
        i=next(i for i in range(j,len(M))if M[i][j])
        M[i],M[j]=M[j],M[i];piv[i],piv[j]=piv[j],piv[i]
        for k in range(j+1,len(M)):
            z=M[k][j]/M[j][j]
            if z:
                for l in range(j,n):M[k][l]-=z*M[j][l]
    W0=[E[i]for i in piv[:n]];dec=inv(W0)[:D];enc=[a[:D]for a in W0]
    ps=[pts[i]for i in piv[:n]]
    assert mm(dec,enc)==eye(D)
    TX=Z(D,D);TY=Z(D,D);ix={z:i for i,z in enumerate(S)}
    for j,(a,b) in enumerate(S):
        if (a+1,b)in I:TX[ix[a+1,b]][j]=Q(1)
        if (a,b+1)in I:TY[ix[a,b+1]][j]=Q(1)
    assert mm(mm(dec,diag([z[0]for z in ps])),enc)==TX
    assert mm(mm(dec,diag([z[1]for z in ps])),enc)==TY
    Ls=[]
    T=eye(D)
    for k in range(1,d+2):
        T=mm(T,TY)
        ns=D-rk(T)
        assert ns==L*sum(min(k,j)for j in range(1,d+2))
        Ls.append(ns)
    U=[(a,b)for a,b in S if a+L*b>=L*d]
    assert len(U)==L*(d+1)
    Yu=[(a,b+1)for a,b in U]
    V=[val(p,Yu)for p in ps]
    assert rk(V)>=L*d
    assert L*d+1==rk([val(p,top)for p in ps])
    return dict(L=L,d=d,D=D,lower=D+L*d,upper=n,coefficients=3*D*D,y_powers=Ls,
                y_top_rank=rk(V))
spec=[(2,1),(3,1),(4,1),(2,2),(3,2),(4,2),(2,3),(4,3)]
rs=[exact(*t)for t in spec]
ans=dict(status='PASS',cases=rs,coefficients=sum(x['coefficients']for x in rs))
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps(dict(status='PASS',cases=len(rs),coefficients=ans['coefficients'])))
