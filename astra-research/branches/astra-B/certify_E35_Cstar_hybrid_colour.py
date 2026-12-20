"""A half-colour, C triangular: five rebated terms per directed arc."""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product,permutations
from random import Random
from pathlib import Path
from sympy import Matrix
from certify_E35_Cstar_nonlocal_bulk import Q
from E33_bulk_trace_evaluator import pinned
import json

C=[[(0,1)],[(1,1)],[(2,1)],[(0,-1),(1,-1),(2,-1)]]
A=[[(0,1)],[(1,1)],[(0,-1)],[(1,-1)]]
B=[[(i,1)]for i in range(4)]
COL=[A,B,C]
K=list(product(range(2),range(4),range(3)))
def add(*W):
    Z=defaultdict(int)
    for s,U in W:
        for i,v in U.items():Z[i]+=s*v
    return {i:v for i,v in Z.items()if v}
def var(a,b):return dict(COL[a][b])
def lin(a,b):return add(*[(v,var(a,i))for i,v in enumerate(b)])
def v0(j,where):return add(*[(1,var(j,i))for i in where])
def lift(j,a,b,c):
    G=[{}, {}, {}];G[j],G[(j+1)%3],G[(j+2)%3]=a,b,c
    return Matrix([G[0].get(i,0)*G[1].get(h,0)*G[2].get(k,0)for i,h,k in K])
def valid_formulas():
    same=Matrix.zeros(24,1);out0=[Matrix.zeros(24,1)for _ in range(3)];inc0=[Matrix.zeros(24,1)for _ in range(3)]
    def val(j,k,c,fac):
        aa,bb,mode,u=Q['repeated_pair_templates'][k]
        x=v0(j,(u,) if mode=='row'else aa);y=v0((j+1)%3,bb if mode=='row'else (u,))
        return lift(j,x,y,c)*fac
    for (j,k,c),v in Q['same_edge_representation']['coefficients']:
        same+=val(j,k,var((j+2)%3,c),int(v))
    for j,k,h in product(range(3),range(6),range(2)):
        M=lin((j+2)%3,Q['two_rebate_output_matrices'][h][k])
        (out0 if h==0 else inc0)[j]+=val(j,k,M,1)
    def D(j):return v0(j,(0,1))
    def P(j):return v0(j,(0,2))
    E=[(0,D(0),P(1), lin(2,(0,-1,0,0)), lin(2,(0,0,-1,0))),
       (0,add((-1,D(0))),v0(1,(1,3)),lin(2,(0,0,0,-1)),lin(2,(0,0,0,-1))),
       (1,D(1),P(2),lin(0,(0,-1,0,0)),lin(0,(0,0,-1,0))),
       (1,v0(1,(2,3)),add((-1,P(2))),lin(0,(0,0,0,-1)),lin(0,(0,0,0,-1)))]
    rep=[(0,var(0,0),v0(1,(0,1,2,3)),D(2),{}),
         (0,D(0),D(1),{},P(2)),
         (1,P(1),P(2),D(0),{}),
         (2,D(2),var(0,0),{},P(1)),
         (2,D(2),var(0,1),{},add((-1,v0(1,(1,3)))))]
    for j in range(3):
        X=[K0 for K0 in [*E,*rep]if K0[0]==j]
        assert out0[j]==sum((lift(j,a,b,c)for j,a,b,c,d in X),Matrix.zeros(24,1)),('out',j)
        assert inc0[j]==sum((lift(j,a,b,d)for j,a,b,c,d in X),Matrix.zeros(24,1)),('in',j)
    cols=[];keys=[]
    for i,(j,a,b,c,d) in enumerate([*E,*rep]):
      for k in range((2,4,3)[(j+2)%3]):
        keys.append((i,k));cols.append(lift(j,a,b,{k:1}))
    MM=Matrix.hstack(*cols);s,z=MM.gauss_jordan_solve(same);s=s.subs(dict.fromkeys(z,0));assert MM*s==same
    return E,rep,[(j,k,str(v))for (j,k),v in zip(keys,s)if v],MM.rank()

def eval(X,E,R,T):
    n=len(X[0][0]);V=range(n)
    s=F(0)
    for i,j,k in permutations(V,3):
        D=X[2][0][k][i]+X[2][1][k][i]
        for b in range(2):
            s+=(-1)**b*X[0][b][i][j]*(X[1][2*b][j][k]+X[1][2*b+1][j][k])*D
    W=[*E,*R];same={(q,k):F(v)for q,k,v in T}
    def z(i,c,x,y):return sum(u*X[i][b][x][y]for b,u in c.items())
    for k,(a,u,v,g,h)in enumerate(W):
        b,c=(a+1)%3,(a+2)%3
        for i,j in permutations(V,2):
            H=[r for r in V if r!=i and r!=j]
            x=z(a,u,i,j);y=z(b,v,i,j)
            F0=sum(z(c,g,j,r)+z(c,h,r,i)for r in H)
            F0+=len(H)*sum(same.get((k,q),0)*X[c][q][i][j]for q in range((2,4,3)[c]))
            s+=x*y*F0
    return s
if __name__=='__main__':
    E,W,T,k=valid_formulas();R=Random(89231);N=[]
    for n in range(3,10):
        for trial in range(3):
            X=[[[[F(R.randrange(-7,8),R.randrange(1,8))if i!=j else F(0) for j in range(n)]for i in range(n)]for a in range((2,4,3)[p])]for p in range(3)]
            X[0].extend([[-u for u in row]for row in X[0][b]]for b in (0,1))
            X[2].append([[-sum(X[2][k][i][j]for k in range(3))for j in range(n)]for i in range(n)])
            s=eval(X,E,W,T);t=pinned(X);assert s==t,(n,trial,s,t)
        N.append(dict(m=n,tests=3))
    J=dict(repeat_per_directed_arc=5,merge_native_sinks=4,edge_updates=E,rebates=W,same_edge=T,same_edge_rank=k,coefficient_rows=len(K),tests=N,scope='one wide A and one thin C restriction of ordinary oriented triangular sector')
    Path('B-E35-CSTAR-HYBRID-HALF-THIN-NONLOCAL-EXACT.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k not in ('edge_updates','rebates')},flush=True)
