"""Local 4→3 replacement between two common-factor pairs in LITA derived schemes."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
import math,sys,json
import numpy as np
from lita_exact_block_rank import read,write,chart,dense,normalize,add,BASE,OLD
from lita_pencil3 import mul,scl,plus,lift
p=65521

def Inv(A):
    n=len(A);W=[list(x)+[F(int(i==j)) for j in range(n)] for i,x in enumerate(A)]
    for i in range(n):
        q=next((k for k in range(i,n) if W[k][i]),None)
        if q is None:return None
        W[i],W[q]=W[q],W[i];v=W[i][i];W[i]=[x/v for x in W[i]]
        for k,r in enumerate(W):
            if k!=i and r[i]:W[k]=[x-r[i]*y for x,y in zip(r,W[i])]
    return [r[n:] for r in W]

def eye(n):return [[F(int(i==j)) for j in range(n)] for i in range(n)]
def solve_rank1(A):
    for i,j in product(range(len(A)),range(len(A[0]))):
        if A[i][j]:
            c=[A[x][j] for x in range(len(A))]; r=[A[i][x]/A[i][j] for x in range(len(A[0]))];
            assert [[x*y for y in r] for x in c]==A
            return c,r
    return None

def chart_mat(T,D):
    # all modes decomposed independently; no flattening approximation
    basis=[];coords=[]
    for i in range(3):
        B,C=chart([dense(row[1+i]) for row in D]);basis.append(B);coords.append(C)
    t=[[[F(0) for _ in basis[2]] for _ in basis[1]] for _ in basis[0]]
    for idx,row in enumerate(D):
        for (i,u),(j,v),(k,w) in product(*(a[idx].items() for a in coords)):
            t[i][j][k]+=u*v*w*row[0]
    return t,basis

def regular(T):
    M,N=T;n=len(M);L=[]
    for a0 in (1,2,3):
        a=plus(M,scl(N,a0)); inv=Inv(a)
        if inv is not None:break
    else:return None,'singular'
    X=mul(inv,N);P=eye(n);tr=sum(X[i][i] for i in range(n));
    # Both original slices are sums of only two rank-one forms. n=3 implies roots 0 and 1/a0.
    if n==3:
        l=F(1,a0);L=[F(0),l,tr-l]
        if len(set(L))!=len(L):return None,'multiple_roots'
    elif n==2:
        # Force two distinct rational roots by touching at most one row of X.
        z=F(0) if X[1][1] else F(1)
        X0=[ [z,F(0)],X[1][:]]
        E=plus(X,scl(X0,-1));L=[z,X0[1][1]]
        if any(E[0]):
            R=mul(a,E);q,r=solve_rank1(R);target=[([-F(a0),F(1)],q,r)]
        else:target=[]
        X=X0
    else:return None,'other_size'
    ans=[] if n==3 else target
    for u in L:
        K=P
        for v in L:
            if u!=v:K=mul(K,scl(plus(X,scl(P,-v)),F(1)/(u-v)))
        Q=mul(a,K);b,c=solve_rank1(Q);ax=[1-a0*u,u];ans.append((ax,b,c))
    return ans,'split'

def hyper(T):
    # With modes (2,2,3), the last leg is a space of 2x2 matrices. Find 3 rank-one basis matrices.
    M=[[T[i][j][k] for i,j in product(range(2),repeat=2)] for k in range(3)]
    def det3(A):return sum(A[0][i]*(A[1][(i+1)%3]*A[2][(i+2)%3]-A[1][(i+2)%3]*A[2][(i+1)%3]) for i in range(3))
    n=[(-1)**i*det3([[z for j,z in enumerate(row) if j!=i] for row in M]) for i in range(4)]
    if not any(n):return None,'hyper_singular'
    candidates=[]
    for u in ([1,0],[0,1],[1,1],[1,-1],[2,1],[1,2]):
        x,y=u[0]*n[0]+u[1]*n[2],u[0]*n[1]+u[1]*n[3]
        for v in ([[y,-x]] if x or y else [[1,0],[0,1]]):
            candidates.append((u,v,[F(q*r) for q in u for r in v]))
    for C in combinations(candidates,3):
        for j in combinations(range(4),3):
            R=Inv([[row[2][l] for row in C] for l in j]);
            if R is None:continue
            Z=mul(R,[[m[l] for m in M] for l in j]);
            return [(u,v,z) for (u,v,_),z in zip(C,Z)],'hyper'
    return None,'hyper_failed'

def split4(D,ax):
    b,c=(ax+1)%3,(ax+2)%3
    D0=[(w,fs[ax],fs[b],fs[c]) for w,*fs in D]
    T,B=chart_mat(None,D0);r=tuple(map(len,B));
    if r[0]!=2 or not (2<=r[1]<=3 and 2<=r[2]<=3):return None,None
    if r in [(2,2,2),(2,3,3)]:V,status=regular(T)
    elif r==(2,2,3):V,status=hyper(T)
    else:
        T1=[[list(x) for x in zip(*v)] for v in T];W0,status=hyper(T1)
        V=None if W0 is None else [(x,z,y) for x,y,z in W0]
    if V is None:return None,status
    assert len(V)<=3
    for i,j,k in product(range(r[0]),range(r[1]),range(r[2])):
        assert T[i][j][k]==sum(x[i]*y[j]*z[k] for x,y,z in V),(r,i,j,k)
    result=[]
    for vs in V:
        U,w=zip(*(lift(x,y) for x,y in zip(B,vs)));t=[None,None,None];t[ax],t[b],t[c]=U
        if all(w):result.append((math.prod(w),*t))
    return result,status

def project(D,ax,rng):
    n=max(max(z[1+ax][::2]) for z in D)+1
    U=rng.integers(0,p,(n,4),dtype=np.int64)
    return np.array([np.array([v%p for v in r[1+ax][1::2]],dtype=np.int64)@U[list(r[1+ax][::2])]%p for r in D])

left=np.array([0,0,0,1,1,2]);right=np.array([1,2,3,2,3,3])
def wedge(P,u,v):
    a,b=P[u],P[v];return (a[left]*b[right]-a[right]*b[left])%p

def run(f):
    rng=np.random.default_rng(550178)
    dims,D=read(f);P=[project(D,ax,rng) for ax in range(3)]
    dead=set();new=[];ct=Counter();S=[]
    for ax in range(3):
        b,c=(ax+1)%3,(ax+2)%3;G=defaultdict(list)
        for i,row in enumerate(D):G[row[1+ax]].append(i)
        W=[];A=[];B=[]
        for j in G.values():
            for i,k in combinations(j,2):
                x,y=wedge(P[b],i,k),wedge(P[c],i,k)
                if x.any() and y.any():W.append((i,k));A.append(x);B.append(y)
        if not W:continue
        A=np.array(A);B=np.array(B);Ac=A[:,::-1]*[1,-1,1,1,-1,1];Bc=B[:,::-1]*[1,-1,1,1,-1,1];ct['pairs']+=len(A)
        for i,(u,v) in enumerate(W):
            if u in dead or v in dead:continue
            cand=np.flatnonzero((Ac[i+1:]@A[i]%p==0)&(Bc[i+1:]@B[i]%p==0))+i+1
            for j in cand:
                x,y=W[j]
                if x in dead or y in dead or D[x][1+ax]==D[u][1+ax]:continue
                cc=(u,v,x,y);ct['double_intersection_candidates']+=1
                res,status=split4([D[k] for k in cc],ax)
                if status:ct[status]+=1
                if not res:continue
                dead.update(cc);new.extend(res);S.append([ax,*cc]);print('split4',f.name,S[-1],status,flush=True);break
    if S:
        V=[x for i,x in enumerate(D) if i not in dead]+new
        name='x'.join(map(str,dims))+f'_m{len(V)}_pencil4_Q.txt.gz';write(BASE/name,dims,V)
        print('scheme',name,flush=True)
    print(f.name,dict(ct),flush=True)
    return dict(file=f.name,counts=dict(ct),splits=S)

if __name__=='__main__':
    files=[Path(z) for z in sys.argv[1:]] or sorted((OLD/'schemes').glob('*_Q.txt.gz'),key=lambda f:int(f.name.split('_')[1][1:]))[:12]
    result=[run(f) for f in files]
    with (BASE/('C-FMM-16-pencil4-'+str(len(files))+'.json')).open('x') as out:json.dump(result,out,indent=2);out.write('\n')
