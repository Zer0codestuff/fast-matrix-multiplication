"""One fixed repeated-label 162-minor for crown9 and all positive integer weights."""
from itertools import product,combinations
from random import Random
from pathlib import Path
from flint import nmod_mat,fmpz_mat,fmpz_poly,fmpq_poly
import json,time,sys
def build(l,seed,groups,q,Z,p):
    rr=Random(seed);N=2*l;X=[[rr.randrange(-5,6)for _ in range(N)]for _ in range(q)]
    for R in X:
        for U in groups:
            for i in U[1:]:R[i]=R[U[0]];R[l+i]=R[l+U[0]]
    if Z is not None:
        h=next(i for i,v in enumerate(Z)if v);g=pow(Z[h],-1,p)
        for R in X:R[h]=-g*sum(R[i]*v for i,v in enumerate(Z)if i!=h)%p
    A=list(combinations(range(q),(q-1)//2));B=list(combinations(range(q),(q+1)//2));J={U:i for i,U in enumerate(B)}
    G=[[0]*(len(A)*N)for _ in range(len(A)*N)];H=[r[:]for r in G]
    def insert(Y,i,j,k,w):
        for t,V in enumerate(A):
            for a in range(q):
                if a in V:continue
                U=tuple(sorted((a,*V)));s=(-1)**U.index(a);Y[J[U]*N+k][t*N+j]+=s*w*X[a][i]
    for i in range(N):insert(G,i,i,i,l-1);insert(H,i,i,i,1)
    for i,j in product(range(l),repeat=2):
        if i==j:continue
        X0=(i,i,l+j);Y0=(i,l+j,l+j)
        for k in range(3):insert(G,X0[k],X0[(k+1)%3],X0[(k+2)%3],1);insert(G,Y0[k],Y0[(k+1)%3],Y0[(k+2)%3],1)
    return G,H,X



if __name__=='__main__':
 import sys
 from fractions import Fraction as Fr
 p=65521;l=5
 case=[('mean+equal',[]),('local-A',[(0,1,0)]),('local-mixed',[(0,1,2)]),('diag-two',[(0,1,1),(2,1,1)]),('anti-two',[(0,1,-1),(2,-1,1)]),('two-A',[(0,1,0),(2,1,0)]),('two-diff',[(0,1,0),(2,0,1)]),('three',[(k,k+4,k*k+3)for k in (0,2,4)]),('many',[(k,k,k*k)for k in range(l)])]
 A=json.loads(Path('B-E35-CROWN-UNWEIGHTED-REAL-EXACT.json').read_bytes())['cases'][0]
 f=lambda x:Fr(x).numerator*pow(Fr(x).denominator,-1,p)%p
 rt=next(iter(__import__('sympy').sqrt_mod(f(A['sqrt_parameter']),p,all_roots=True)))
 known_all=[(str(j),[(f(a)+rt*f(b))%p for a,b in A['terms'][j][1]])for j in range(15)];known=known_all[:3]
 def span(q,X):
  A=list(combinations(range(q),(q-1)//2));B=list(combinations(range(q),(q+1)//2));J={v:i for i,v in enumerate(B)}
  G=[[0]*(len(A)*15)for _ in range(len(B)*10)]
  for i,(_,a)in enumerate(known_all):
   Z=[sum(x*y for x,y in zip(row,a))%p for row in X]
   for j,T in enumerate(A):
    for k,e in enumerate(Z):
     if not e or k in T:continue
     Y=tuple(sorted((k,*T)));s0=(-1)**Y.index(k)*e;u=J[Y]*10
     for z,v in enumerate(a):G[u+z][len(A)*i+j]=s0*v%p
  return nmod_mat(G,p).rank()
 for q in map(int,sys.argv[1:]):
  for seed in range(129085,129088):
   out=[]
   for name,Y in case:
    r=[]
    for k in (0,1,3):
     Z=[k]*(2*l)
     for i,x,y in Y:Z[i]+=x;Z[l+i]+=y
     v=(sum(Z[:l])-sum(Z[l:]))*pow(l,-1,p)%p
     for i in range(l,2*l):Z[i]+=v
     Z=[z%p for z in Z]
     if not any(Z):continue
     G,H,X=build(l,seed,[],q,Z,p);r.append([nmod_mat(G,p).rank(),span(q,X)])
    out.append((name,r))
   for name,Z in known:
    G,H,X=build(l,seed,[],q,Z,p);out.append((name,[[nmod_mat(G,p).rank(),span(q,X)]]))
   print(q,seed,out,flush=True)
