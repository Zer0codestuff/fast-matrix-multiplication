"""Find pair-kernel directions coming from unobserved completions, without full Kronecker arrays."""
from collections import Counter,defaultdict
from fractions import Fraction as F
import json,sys
import numpy as np
import sympy as sp
from C22_simultaneous_gauge import init,eliminate,BASE,labels
from lita_exact_block_rank import normalize,dense,add,write
from C22_pencil_fallback import run_pencil
from lita_triangle_bridge import tensor

def asF(x):return F(int(x.numerator),int(x.denominator))

def gauge_candidates(D,B,alive,found,den):
    n=len(B);u=dict();new=[]
    if len(found)>3:return []
    for i,x in enumerate(found):
        x0=np.array([int(t*sp.ilcm(*[t.denominator for t in x])) for t in x],dtype=np.int64);X=B@x0
        G=defaultdict(list)
        for k in np.flatnonzero(alive&(X!=0)):
            r=tuple((int(j),str(F(int(D[k,j]),int(X[k])))) for j in np.flatnonzero(D[k]));
            if r:G[r].append(int(k))
        cnt=Counter(map(len,G.values()));b=max(G.values(),key=len) if G else []
        new.append((i,x0,X,cnt,b))
    return new

def run(n,joint=3):
    S,Z,V,rs,cs=init(n);P=[list(x[2]) for x in Z];A=labels(n//2);d=n//2;
    if joint>=1:P[1][3*n-1]=A['T',0,2,d,2]
    if joint>=2:P[1][n-1]=A['T',0,2,d,4]
    if joint>=3:P[1][2*n+6]=A['T',0,1,2,3]
    E=[eliminate(B,D,W) for (B,D,_),W in zip(Z,P)];original_np=[F(1),F(1)];L=[E[0][0],E[1][0]];mask=[Y.any(axis=1) for Y in L];acts=[];indices=[A['B',r,j] for r in (0,2,3) for j in [14,16,15,23,0]];
    for ax in (1,0):
        R,A0,dd=E[ax];B,D,_=Z[ax];alive=mask[1-ax];chosen=np.flatnonzero(alive&~mask[ax]);J=np.union1d(chosen,indices).astype(np.int64);N=sp.Matrix(B[chosen].tolist());K=sp.Matrix(B[J].tolist());
        v0=N.nullspace();V0=K.nullspace();print('ghost net',n,ax,len(chosen),len(v0),len(V0),flush=True);
        C=gauge_candidates(L[ax],B,alive&mask[ax],V0,dd)
        for i,x,X,h,I in C:print('ghost candidate',ax,i,dict(h),I[:8],flush=True)
        best=max(C,key=lambda r:len(r[-1])) if C else None
        if best and best[-1]:
            i,x,X,h,I=best;j=I[0];den=int(X[j]);g=L[ax][j,:].copy()
            L[ax]=L[ax]*den-X[:,None]*g
            E[ax]=(L[ax],A0,dd*den);mask[ax]=L[ax].any(axis=1);acts.append(dict(axis=ax,ghost_count=len(v0),ghost_conditioned=len(V0),direction=list(map(int,x)),pivot=j,removed=I));
    S0=S;live=mask[0]&mask[1];m=len(V);D0=[];id0={};
    for i in np.flatnonzero(live):
        w=S0.weights[i]/(E[0][2]*E[1][2]);R=[]
        for ar in (L[0][i],S0.factors[1][i].ravel(),L[1][i].reshape(m,n).T.ravel()):
            a,c=normalize({int(k):int(ar[k]) for k in np.flatnonzero(ar)});w*=c;R.append(a)
        id0[int(i)]=len(D0);D0.append((w,*R))
    new=[];dead=set();border=[]
    for r in (0,2,3):
        I=[A['B',r,j] for j in [14,16,15,23,0]]
        if not set(I).issubset(id0):border.append([r,'missing']);continue
        idx=[id0[i] for i in I];T=[(D0[i][0],D0[i][3],D0[i][1],D0[i][2]) for i in idx];Y,l,st=run_pencil(T);border.append([r,l,st]);
        if Y:
            assert tensor(Y)==tensor(T);new.extend((w,aa,bb,cc) for w,cc,aa,bb in Y);dead.update(idx)
    W=[v for i,v in enumerate(D0) if i not in dead]+new;out=BASE/f'{m}x{n}x{n}_m{len(W)}_C22_ghost_k{joint}_Q.txt.gz';
    if not out.exists():write(out,(m,n,n),W)
    log=dict(n=n,joint=joint,actions=acts,borders=border,rank=len(W),output=out.name);print(log,flush=True)
    (BASE/f'C-FMM-26-ghost-n{n}-k{joint}.json').write_text(json.dumps(log,indent=2)+'\n')

if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
