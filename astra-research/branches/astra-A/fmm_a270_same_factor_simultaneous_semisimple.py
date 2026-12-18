"""Exact admissibility test for simultaneous independent GL rebases of every repeated-axis block."""
from fmm_a06_quotient_flip import sparse,tensor,Elim
from collections import defaultdict,Counter
from pathlib import Path
from itertools import product
import argparse, json, sympy as sp
from fractions import Fraction as F


def null_columns(C,prime=None):
 J=Elim([],prime);K=[];P=[]
 for i,col in enumerate(C):
    z,t=J.reduce(col,{i:1},trace=True)
    if not z:K.append(t);continue
    j=min(z);v=z[j];g=pow(v,-1,prime) if prime else F(1,v)
    if prime:z={i0:x*g%prime for i0,x in z.items()};t={i0:x*g%prime for i0,x in t.items()}
    else:z={i0:x*g for i0,x in z.items()};t={i0:x*g for i0,x in t.items()}
    J.hist[j]=(z,t);P.append(i)
 return P,K


def group(A,k):
 H=defaultdict(list);sg={}
 for i,v in enumerate(A[k]):
    a=next(x for x in v if x);sg[i]=a;H[tuple(x//a for x in v)].append(i)
 return list(H.values()),sg


def rank_lower_lemma(D):
 # Returns group components with rational full eigenbasis, all exactly checked.
 H=[]
 for B in D:
    M=sp.Matrix(B);N=[];lam=[]
    for t,_,R in M.eigenvects():
       if not t.is_Rational:return None
       N.extend(R);lam.extend([t]*len(R))
    if len(N)!=len(B):return None
    V=sp.Matrix.hstack(*N);assert V.det()!=0 and M*V==V*sp.diag(*lam)
    H.append((V,lam))
 return H


def main():
 p=argparse.ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.seed.read_bytes());T=[Z[s] for s in 'uvw'];R=len(T[0]);Q=[]
 for k in range(3):
    G,sg=group(T,k);i,j=(k+1)%3,(k+2)%3;maps=[];C=[];dims=[];I0=[]
    for g,B in enumerate(G):
       U=[[sg[l]*x for x in T[i][l]] for l in B];V=[T[j][l] for l in B];r=len(B)
       assert sp.Matrix(U).rank()==sp.Matrix(V).rank()==r
       for l,m in product(range(r),repeat=2):
          C.append(tensor(U[l],V[m]));maps.append((g,l,m))
          if l==m:I0.append(len(C)-1)
    P,K=null_columns(C,65521);p0,_=null_columns([C[t] for t in I0],65521);assert len(p0)==R
    E,KK=null_columns(C) if K else (P,[])
    assert len(E)==len(P)
    rows=[]
    for e in KK:
       T0={}
       for t,x in e.items():
          for f,y in C[t].items():T0[f]=T0.get(f,0)+x*y
       assert not any(T0.values())
       D=[[[F(0) for _ in g] for __ in g] for g in G]
       for q,c in e.items():g,l,m=maps[q];D[g][l][m]=c
       J=rank_lower_lemma(D);rows.append(dict(relation=[[q,str(c)] for q,c in e.items()],blocks=[dict(slots=g,matrix=[[str(c) for c in r] for r in D[b]]) for b,g in enumerate(G) if len(g)>1 and any(z for v in D[b] for z in v)],split_semisimple=J is not None))
    d=dict(fixed_axis='uvw'[k],blocks=dict(Counter(map(len,G))),columns=len(C),rank_exact=len(E),nullity=len(KK),relations=rows)
    Q.append(d);print({s:n for s,n in d.items() if s!='relations'},flush=True)
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),m=R,modes=Q,scope='All simultaneous independent Q rebases on each exact same-factor group, then elimination via dependence of pair columns in the two opposite axes. A possible pair dependence corresponds exactly to a global dyad relation with split semisimple coefficient matrices in all blocks. Does not cover changing which slots share a factor, mixed-axis states or general rank reductions.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
