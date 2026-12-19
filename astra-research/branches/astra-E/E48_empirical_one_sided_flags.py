"""Finite exact optimization of two-level support masks over arbitrary rational outer gauges."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import product,combinations
from functools import lru_cache as memo
from time import perf_counter
from fractions import Fraction as F
from math import gcd,lcm
import sys,json
from sympy import Matrix
from flint import fmpq_mat,fmpq
from verify_E33_rank48_seed_and_color_fusion import parse
p=Path(__file__).resolve().parent
def read(Q,R):
 X=[]
 for rec in R['multiplications']:
    _,e=rec.split('=',1);aa,bb=e.split(')*(');X.append([parse(aa.strip()[1:],'a'),parse(bb.strip()[:-1],'b'),{}])
 for s in R['elements']:
    n,f=s.split('=',1);i,j=map(int,n.strip()[1:])
    for u,v in parse(f,'m').items():X[int(u[1:])-1][2]['c'+str(j)+str(i)]=v
 return [[Matrix([[U.get(f'{q}{a}{b}',0) for b in range(1,Q[(j+1)%3]+1)] for a in range(1,Q[j]+1)]) for j,(q,U) in enumerate(zip('abc',T))] for T in X]

def bounded_span(W,B):
    if not B or W.cols==0:return W
    q,k=W.shape
    # Sympy's kernel basis has one distinct free-coordinate one-hot row per generator.
    E=[tuple(map(F,map(str,W[:,j])))for j in range(k)]
    L=[lcm(*(z.denominator for z in v))for v in E]
    def height(v):return max(map(abs,v))
    if all(height(tuple(z*e for z in v))<=B for e,v in zip(L,E,strict=True)):
        return Matrix.hstack(*(W[:,j]*L[j]for j in range(k)))
    H=[];Z=[]
    for a in product(range(-B,B+1),repeat=k):
        i=next((i for i,v in enumerate(a)if v),None)
        if i is None or a[i]<0 or gcd(*a)>1:continue
        X=tuple(sum(a0*v[j]for a0,v in zip(a,E)if a0)for j in range(q))
        if any(abs(x)>B or x!=int(x)for x in X):continue
        v=Matrix(a)
        if Matrix.hstack(*H,v).rank()>len(H):H.append(v);Z.append(Matrix(X))
        if len(H)==k:break
    return Matrix.hstack(*Z)if Z else Matrix.zeros(q,0)
def mask_axis(T,j,B=0,mode='both'):
 q=T[0][j].rows
 def raf(Z):
    if not Z:return ()
    X,r=fmpq_mat([[fmpq(t.numerator,t.denominator) for t in row] for row in Z]).rref();return tuple(tuple(F(int(X[i,k].numerator),int(X[i,k].denominator)) for k in range(q)) for i in range(r))
 @memo(None)
 def merge(A,B):
    if not A:return B
    if not B:return A
    return raf(tuple(sorted(set(A)|set(B))))
 def subspaces(forms,restrict):
    C=[raf(tuple(tuple(F0(v) for v in x) for x in M.tolist())) for M in forms for F0 in [lambda v:F(str(v))]]
    I=sorted(set(C)-{()});I=[Q for Q in I if len(Q)<q];R=[()];seen={()}
    for V in R:
      for U in I:
        x=merge(V,U)
        if len(x)<q and x not in seen:seen.add(x);R.append(x)
    S=[]
    for V in R:
        bit=sum(1<<j for j,U in enumerate(C) if len(U)<=len(V) and merge(V,U)==V)
        if V:
            G=fmpq_mat([[fmpq(t.numerator,t.denominator) for t in row] for row in V]).nullspace() if hasattr(fmpq_mat,'nullspace') else None
            if G is not None:
                Z,r=G;W=Matrix([[F(int(Z[i,j].numerator),int(Z[i,j].denominator)) for j in range(r)]for i in range(q)])
            else:W=Matrix.hstack(*Matrix(V).nullspace())
        else:W=Matrix.eye(q)
        W=bounded_span(W,B if restrict else 0);S.append((bit,W))
    return S
 A=subspaces([U[j].T for U in T],mode in ('both','left'));C=subspaces([U[(j+2)%3] for U in T],mode in ('both','right'));U0=[]
 for r in range(q):
    if not r:U0.append([(2**len(T)-1,[]) ]);continue
    D=defaultdict(list)
    for i,(a,X) in enumerate(A):
        if X.cols<r:continue
        for h,(b,Y) in enumerate(C):
            if Y.cols>=r:D[a|b].append((i,h))
    W=[]
    for s in sorted(D,key=lambda h:-h.bit_count()):
        if any(s|t==t for t,*x in W):continue
        for i,j0 in D[s]:
            P0=A[i][1].T;P1=C[j0][1];M=P0*P1
            L0=None
            for I in combinations(range(M.rows),r):
              for J in combinations(range(M.cols),r):
                Y=M.extract(I,J)
                if Y.det():L0=(I,J,Y.inv());break
              if L0:break
            if not L0:continue
            I,J,Y=L0;X=P0.extract(I,range(q));V=P1.extract(range(q),J);Z=Matrix.hstack(V,*X.nullspace());assert Z.det()
            a0=Z.inv()[:r,:];b0=Z[:,:r];mask=0
            k0=j
            for k,UU in enumerate(T):
                if not any(a0*UU[k0]) or not any(UU[(k0+2)%3]*b0):mask|=1<<k
            assert mask|s==mask
            W.append((mask,[[str(v) for v in row] for row in Z.tolist()]));break
    remove=[]
    for s,P0 in sorted(W,key=lambda z:-z[0].bit_count()):
        if not any(s|x==x for x,P1 in remove):remove.append((s,P0))
    U0.append(remove)
 return U0,[len(A),len(C)]
def run(path,maxouter,B,mode):
 J=json.load(open(path));M=J['outer_sources'];db={q['file']:q for q in json.load(open(p.parents[2]/'.local/ref/renew/solven.json'))['schemes'] if q.get('file')};D=[];t0=perf_counter()
 for i,R in enumerate(M):
    if i>=maxouter:break
    Q=R['shape'];T=read(Q,db[R['file']]);U=[];N=[]
    for j in range(3):
        X,z=mask_axis(T,j,B if Q[j]>2 else 0,mode);U.append(X);N.append(z)
    H=dict(source_id=i,source=R,flags=U,subspaces=N);D.append(H)
    print(i,Q,R['rank'],N,[[len(q) for q in x]for x in U],round(perf_counter()-t0,1),flush=True)
    (p/f'E48-empirical-bounded-directions-B{B}-{mode}.json').write_text(json.dumps(D,indent=2)+'\n')
if __name__=='__main__':run(Path(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])
