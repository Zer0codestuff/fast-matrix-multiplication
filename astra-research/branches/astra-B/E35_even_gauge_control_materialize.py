"""Independent exact even masked comparator using optimized row & column spaces."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from math import gcd,lcm
from collections import defaultdict,deque
import gzip,sys,json,time,hashlib
from sympy import Matrix,eye
from install_E51_column_aggregate import load,read,normalize,norm
from E35_three_defect_triple_star_masks import archival
from E35_logical_potential_merge_search import compressed
from apply_E35_logical_potential_cover import add


def basis(R,C,r0,c0,preferred=None):
    n=R.cols;k=R.rows;I=eye(n);A=[];K=[];P=[]
    for i in range(C.rows):
        x=C[i,:].T;y=R*x
        if Matrix.hstack(*P,y).rank()>len(P):P.append(y);A.append(x)
        else:
            if P:x-=Matrix.hstack(*A)*Matrix.hstack(*P).gauss_jordan_solve(y)[0]
            assert not any(R*x);K.append(x)
    Q=sorted(r0&c0);X=sorted(c0-r0);Y=sorted(r0-c0);assert (len(A),len(K))==(len(Q),len(X))
    G=[None]*n
    for j,x in [*zip(Q,A,strict=True),*zip(X,K,strict=True)]:G[j]=x
    for j in Y:
        for i in range(n):
            v=I[:,i];z=R*v
            if Matrix.hstack(*P,z).rank()>len(P):G[j]=v;P.append(z);break
    used=[z for z in G if z is not None];free=[j for j,z in enumerate(G)if z is None]
    candidates=R.nullspace()
    if preferred is not None:
        U=Matrix.hstack(*[G[j]for j in sorted(r0)]) if r0 else Matrix.zeros(n,0)
        I0=R*U
        Q=U*I0.inv() if r0 else Matrix.zeros(n,0)
        S0=(eye(n)-Q*R)*preferred
        candidates=[S0[:,j]for j in range(n)]+candidates
    for w in candidates:
        if not free:break
        if Matrix.hstack(*used,w).rank()>len(used):G[free.pop(0)]=w;used.append(w)
    assert all(z is not None for z in G);U=Matrix.hstack(*G);assert U.det()!=0;H=U.inv()*C.T;assert not any((R*U)[i,j]for i in range(k)for j in range(n)if j not in r0);assert not any(H[i,j]for i in range(n)if i not in c0 for j in range(C.rows));return U


def transfer(path,GG,masks,mapped=False,skip_compression=False):
    W=[];index=[];lost=[[],[],[]];n=len(GG[0].tolist());H=[g.inv().T for g in GG]
    def sparse(X):return [tuple((i,F(t))for i,t in enumerate(V)if t)for V in X.tolist()]
    Gr,Hr=[list(map(sparse,X))for X in (GG,H)];TT=[];den=[]
    gr=[lcm(*(q.denominator for R in W0 for _,q in R))for W0 in Gr];hr=[lcm(*(q.denominator for R in W0 for _,q in R))for W0 in Hr]
    for k in range(3):
        j=(k+1)%3;d=gr[k]*hr[j];den.append(d);TT.append([[(a*n+b,int(x*gr[k])*int(y*hr[j]))for a,x in Gr[k][i]for b,y in Hr[j][l]if a*n+b not in masks[k]]for i,l in product(range(n),repeat=2)])
    with gzip.open(path,'rt')as f:
        SZ,a=load(f);assert SZ==(n,n,n)
        for idx,(w,D) in enumerate(map(read,f)):
            T=[]
            for k,(F0,Y) in enumerate(zip(D,TT,strict=True)):
                R=defaultdict(int)
                for i,c in F0:
                    for j,v in Y[i]:R[j]+=v*c
                V=tuple((j,v)for j,v in sorted(R.items())if v)
                if not V:lost[k].append(idx);T.append(());w=F(0);continue
                q=gcd(*(v for j,v in V));w*=F(q,den[k]);T.append(tuple((j,v//q)for j,v in V))
            if w:W.append((w,tuple(T)));index.append(idx)
    V,c=(W,[]) if skip_compression else compressed(W);J=dict(source=str(path),raw=len(W),rank=len(V),savings=c,phase_omissions=list(map(len,lost)),union=len(set.union(*(set(V)for V in lost))))
    if mapped:
        assert len(W)==len(V)
        def key(term):
            w,H=term;P0=[]
            for T in H:
                x,y=norm(T);w*=y;P0.append(x)
            return w,tuple(P0)
        M=defaultdict(deque)
        for i,T in zip(index,W,strict=True):M[key(T)].append(i)
        J['source_index']=[M[key(T)].popleft()for T in V]
    return J,V


def run(cand,spec):
    t0=time.monotonic();p=Path(cand);J=json.loads(p.read_text());n=J['shape'][0];M=[set(J[k+'_holes'])for k in 'ABC'];R=[{i//n for i in Z}for Z in M];C=[{i%n for i in Z}for Z in M];K=[json.loads(Path(p).read_text())for p in spec];F0=[z['winner']for z in K];G=[basis(Matrix(F0[k]['row_rays']),Matrix(F0[(k-1)%3]['column_rays']),R[k],C[(k-1)%3])for k in range(3)];D,V=transfer(Path(K[0]['archive']),G,M)
    L=p.name.removesuffix('-certificate.json')+'-even-optimized';D['physical']=archival(n,V,L+f'-m{len(V)}',M);D.update(shape=[n]*3,mask_certificate=p.name,seconds=time.monotonic()-t0,scope='physically valid independent even source gauge with exact column/row support, not all gauge optimum',gauge=[[[str(t)for t in V]for V in Z.tolist()]for Z in G]);Path(L+'-certificate.json').write_text(json.dumps(D,indent=2)+'\n');print({k:v for k,v in D.items()if k!='gauge'},flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2:5]if len(sys.argv)>3 else [sys.argv[2]]*3)
