"""Compete with B's native potential method on the literal same masks using F77."""
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict
from fractions import Fraction as F
from math import gcd,lcm
from sympy import Matrix,eye
import json,sys,time,gzip
from install_E51_column_aggregate import load,read,normalize
from E35_odd_triangle_star_potential_materialize import verify

def transfer(src,G,M):
    sz=tuple(W.rows for W in G)
    def sparse(W):
        var=[tuple((i,F(c))for i,c in enumerate(V)if c)for V in W.tolist()];d=lcm(*(x.denominator for V in var for _,x in V))
        return d,[tuple((i,int(x*d))for i,x in V)for V in var]
    Z=[sparse(G0.inv().T)for G0 in G];Y=[sparse(G0)for G0 in G];U=[];dropped=[]
    X=[]
    for k in range(3):
        q=(k+1)%3;a,GG=Z[k];b,HH=Y[q]
        V=[tuple((i*sz[q]+j,c*d)for i,c in GG[x]for j,d in HH[y]if i*sz[q]+j not in M[k])for x,y in product(range(sz[k]),range(sz[q]))]
        X.append((a*b,V))
    with gzip.open(src,'rt')as f:
        S,r=load(f);assert S==sz
        for t,(w,V)in enumerate(map(read,f)):
            P=[]
            for (d,A),W in zip(X,V,strict=True):
                R=defaultdict(int)
                for i,v in W:
                    for j,c in A[i]:R[j]+=c*v
                q=gcd(*(z for z in R.values()if z))
                if not q:break
                w*=F(q,d);P.append(tuple((j,z//q)for j,z in sorted(R.items())if z))
            if len(P)==3:U.append((w,tuple(P)))
            else:dropped.append(t)
    return U,dropped

def run(cert):
    t0=time.monotonic();J=json.loads(Path(cert).read_text());S=tuple(J['shape']);d=S[0]//2;s=len(J['cutset']);assert S==(16,16,17)
    assert 3<=s<=5
    M=[set(J[g+'_holes'])for g in 'ABC'];Arows=sorted({i//S[1]for i in M[0]});Acols=sorted({i%S[1]for i in M[0]});Ccols=sorted({i%S[0]for i in M[2]});Crow=min({i//S[0]for i in M[2]});assert len(Ccols)==2*s-1
    k=min(4,len(Arows),len(Acols));E=(sorted(set(Arows)-set(Ccols))+sorted(set(Arows)&set(Ccols)))[:k];F0=Ccols;r=len(set(E)&set(F0));K=list(range(3,3+k));H=list(range(3,3+len(Acols)));assert len(H)==len(Acols)
    I=eye(S[0]);L=d-1;U=[I[:,d]-I[:,d+h]for h in K];VV=[None]*S[0]
    for j,u in zip(E,U,strict=True):VV[j]=u
    def a(i):return I[:,L]+(I[:,i]if i<L else I[:,i]*0)
    def b(i):return a(i)-I[:,d+i]
    idx=iter(range(d));C=Matrix.hstack(*[(b(K[E.index(j)])if j in E else a(next(idx)))for j in F0]).T
    for q,j in enumerate(F0):
        v=eye(len(F0))[:,q]
        if VV[j]is None:
            y,z=C.gauss_jordan_solve(v);VV[j]=y.subs({i:0 for i in z})
        assert C*VV[j]==v
    for j in E:
        if j not in F0:assert not any(C*VV[j])
    free=[j for j in range(len(VV))if VV[j]is None];live=[v for v in VV if v is not None]
    for v in C.nullspace():
        if not free:break
        if Matrix.hstack(*live,v).rank()>len(live):VV[free.pop(0)]=v;live.append(v)
    assert not free
    GI=Matrix.hstack(*VV)
    Jq=[None]*S[1]
    for i,j in zip(Acols,H,strict=True):Jq[i]=I[:,d+j]
    unused=iter(sorted(set(range(S[1]))-{d+j for j in H}));GJ=Matrix.hstack(*(v if v is not None else I[:,next(unused)]for v in Jq))
    X=eye(S[2]);perm=list(range(S[2]));perm[Crow],perm[-1]=perm[-1],perm[Crow];GK=X[:,perm]
    assert all(G.det()for G in (GI,GJ,GK))
    src=Path('../astra-E/16x16x17_m2385_Q_odd_LITA_successive_defect_fill.txt.gz');W,dead=transfer(src,(GI,GJ,GK),M);z=len(W)
    est=2385-(k*(3*len(Acols)-1)+d*len(F0)-r*(len(Acols)-1));assert z<=est,(z,est)
    name='x'.join(map(str,S))+f'_m{z}_Q_B-E35-ODD-F77-EXACT-SAME-TRIANGLE-MASK-s{s}'
    W0=verify(S,W,name,M);R=dict(shape=S,rank=z,rank_predicted=est,source=str(src),mask_certificate=cert,selected_A_star_rows=E,all_A_rows=Arows,C_row=Crow,C_columns=Ccols,overlap=r,omission_count=len(dead),physical=W0,seconds=time.monotonic()-t0,**{g+'_holes':J[g+'_holes']for g in 'ABC'})
    Path(name+'-certificate.json').write_text(json.dumps(R,indent=2)+'\n');print({k:v for k,v in R.items()if k not in ('A_holes','B_holes','C_holes')},flush=True)
if __name__=='__main__':run(sys.argv[1])
