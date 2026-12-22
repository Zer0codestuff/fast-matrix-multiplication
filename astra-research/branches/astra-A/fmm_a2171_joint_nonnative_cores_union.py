#!/usr/bin/env python3
'''Join the two actual overlapping nonnative exact cores into one fixed target.'''
from pathlib import Path
from itertools import product,combinations
from collections import Counter,defaultdict
from fractions import Fraction as Q
import json,random,time,argparse,hashlib
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2158_verify_alternate_r17_and_full_6square import exact_tensor
from fmm_a2130_independent_lifted_width8_exact import replay
from fmm_a2030_KW_nonuniform_exact_Q import ker,solve
from fmm_a2027_KW_nonuniform_sections import components
from fmm_a2035_KW_mixed_bank_152 import block_opt
from fmm_a2027_KW_nonuniform_sections import dyad,nullspace,tensor
from fmm_a2028_KW_optimal_free_bank import solve as solve2


def chart(P):
 J=json.load(Path(P).open());return [[[Q(x)for x in r]for r in t]for t in zip(*(J[k]for k in 'uvw'))]

def embed(F,B):
 C=[[{int(i):Q(z)for i,z in D.items()}for D in v]for v in B]
 return [[ [sum(x*C[h][j].get(i,0)for j,x in enumerate(v))for i in range(36)]for h,v in enumerate(t)]for t in F]

def canon(t,h):
 a,b=(h+1)%3,(h+2)%3;v=next(x for x in t[a]if x);w=next(x for x in t[b]if x)
 return (tuple(x/v for x in t[a]),tuple(x/w for x in t[b])),[x*v*w for x in t[h]]

def gg(I,K,T,h,rng):
 best=[T[i][h].copy()for i in I];size=sum(any(v)for v in best)
 if not K:return 0
 for j in range(70):
  k=(K[j] if j<len(K) else K[rng.randrange(len(K))]);rank0=Counter(T[i][h]!=[0]*36 for i in k)
  H=Counter(tuple(-x/z for x in T[i][h])for i,z in k.items())
  w=H.most_common(1)[0][0];z=0
  if not any(w):continue
  q=H[w]-H[tuple(Q(0)for v in range(36))]
  if q<0 or (q==0 and rng.randrange(3)):continue
  for i,t in k.items():T[i][h]=[x+t*y for x,y in zip(T[i][h],w)]
  r=sum(any(T[i][h])for i in I)
  if r<size:size=r;best=[T[i][h].copy()for i in I]
 for i,v in zip(I,best):T[i][h]=v
 return size

def rational(A,h,rng):
 a,b=(h+1)%3,(h+2)%3;R={};m=len(A)
 for i,(p,G) in enumerate(A):
    for t in G:
        k,z=canon(t,h);S=R.setdefault(k,[[Q(0)]*36 for j in range(m)]);S[i]=[a+b for a,b in zip(S[i],z)]
 Tx=[];P=[]
 for (Y,Z),U in R.items():
    t=[None]*3;t[h]=U[0].copy();t[a]=list(Y);t[b]=list(Z);Tx.append(t);P.append(U)
 D=[{36*i+j:u*v for i,u in enumerate(Y)if u for j,v in enumerate(Z)if v}for Y,Z in R];K=ker(D);H={sum(1<<j for j in u):u for u in K};assert len(H)==len(K)
 C=components(list(H),Tx);stats=[]
 for I,K0 in C:
    j=min(range(m),key=lambda j:sum(any(P[i][j])for i in I));
    for i in I:Tx[i][h]=P[i][j].copy()
    r0=sum(any(Tx[i][h])for i in I);P0=solve(I,[H[k]for k in K0],Tx,h,limit=30000)
    if P0 is None:P0=['local only',gg(I,[H[k]for k in K0],Tx,h,rng)]
    stats.append([len(I),len(K0),r0,sum(any(Tx[i][h])for i in I),P0])
 G=[t for t in Tx if all(any(v)for v in t)]
 assert exact_tensor(G)==exact_tensor(A[0][1]);return G,[len(R),len(H)],stats

def binary(A,h):
 a,b=(h+1)%3,(h+2)%3;R={};n=len(A)
 for i,(_,G)in enumerate(A):
    for t in G:
        S=tuple(sum((Q(z).numerator&1)<<j for j,z in enumerate(v))for v in t);assert all(Q(z).denominator&1 for v in t for z in v)
        V=R.setdefault((S[a],S[b]),[0]*n);V[i]^=S[h]
 T=[];P=[]
 for (Y,Z),W in R.items():
    v=[0]*3;v[a]=Y;v[b]=Z;v[h]=W[0];T.append(v);P.append(W)
 K=nullspace([dyad(t[a],t[b])for t in T]);C=components(K,T);out=[]
 for I,K0 in C:
    j=min(range(n),key=lambda j:sum(bool(P[i][j])for i in I));
    for i in I:T[i][h]=P[i][j]
    r0=sum(bool(T[i][h])for i in I);P0=solve2(I,K0,T,h,limit=100000)
    if P0 is None:P0=block_opt(I,K0,T,h,'sat',5)
    out.append([len(I),len(K0),r0,sum(bool(T[i][h])for i in I),P0])
 G=[t for t in T if all(t)];assert tensor(G,6,6,6)==tensor([[sum((Q(x).numerator&1)<<i for i,x in enumerate(v))for v in t]for t in A[0][1]],6,6,6);return G,[len(R),len(K)],out

def main():
 p=argparse.ArgumentParser();p.add_argument('--tag',default='scan0');Q0=p.parse_args();rng=random.Random(2171)
 src,F=next(load());Z=json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'));assert src==Z[0]['source']==Z[1]['source'];F=[[[Q(v.get(i,0))for i in range(36)]for v in t]for t in F];U=sorted(set(Z[0]['active']+Z[1]['active']));A=[('old',[F[i]for i in U])]
 for k,name in [(0,'FMM-A2166-alt23-scan0-r22-verified-Q.json'),(1,'FMM-A2157-r17-alternate-chart-lift-result-TERNARY-EXACT-0.json'),(1,'FMM-A2160-core17-param--2-1-exact.json')]:
    G=[F[i]for i in U if i not in set(Z[k]['active'])]+embed(chart(name),Z[k]['bases']);assert len(G)==len(U)and exact_tensor(G)==exact_tensor(A[0][1]);A.append((name,G))
 print('joint active',len(U),'intersection',len(set(Z[0]['active'])&set(Z[1]['active'])),flush=True)
 O=[];best=len(U)
 for fld in ('Q','F2'):
    for h in range(3):
        G,shape,R=rational(A,h,rng)if fld=='Q'else binary(A,h);z=dict(field=fld,axis=h,cols=shape[0],nullity=shape[1],products=len(G),stats=R);O.append(z);print(z,flush=True)
        if len(G)<best:
            best=len(G);name=f'FMM-A2171-{Q0.tag}-joint-core-{fld}-r{best}-candidate.json';Path(name).write_text(json.dumps(dict(metadata=z,active=U,terms=[[[str(x)for x in v]for v in t]for t in G]if fld=='Q'else G),separators=(',',':'))+'\n')
            if fld=='Q':assert replay([t for i,t in enumerate(F) if i not in set(U)]+G)==46656
 Path(f'FMM-A2171-{Q0.tag}-joint-core-union-result.json').write_text(json.dumps(dict(source=src,active=U,best=best,rows=O),indent=2)+'\n')
if __name__=='__main__':main()
