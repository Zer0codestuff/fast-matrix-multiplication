"""True characteristic-zero tight contractions confine every slot of the nonlinear fixed-factor fiber."""
from pathlib import Path
from itertools import permutations
from collections import Counter
from fractions import Fraction as F
import random, numpy as np, argparse, json, time
from flint import nmod_mat,fmpq_mat


def modv(x,p):
 return x.numerator*pow(x.denominator,-1,p)%p

def nmod(A,p):return nmod_mat(A.tolist() if hasattr(A,'tolist') else A,p)

def pivots(A,p):
 R,r=nmod(A,p).rref();return [next(j for j in range(R.ncols()) if R[i,j]) for i in range(r)]

def intersect(U,V,w):
 if U is None:return [[F(x) for x in v] for v in V]
 J=fmpq_mat([[str(F(x)) for x in v] for v in U]+[[str(-F(x)) for x in v] for v in V]).transpose();E,r=J.rref();P=[next(j for j in range(E.ncols()) if E[i,j]) for i in range(r)];C=sorted(set(range(E.ncols()))-set(P));assert C
 S=[]
 for b in C:
    q=[F(int(i==b)) for i in range(E.ncols())];
    for i,j in enumerate(P):q[j]=-F(str(E[i,b]))
    S.append([sum(a*b for a,b in zip(u,q)) for u in zip(*U)])
 assert len(S)<=len(U);assert len(S)<=len(V)
 return S

def main():
 p=argparse.ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('out',type=Path);p.add_argument('--samples',type=int,default=3000);p.add_argument('--fixed',choices='uvw',required=True);a=p.parse_args();T=json.loads(a.seed.read_bytes());ax='uvw'.index(a.fixed);sides=[(ax+1)%3,(ax+2)%3];A=[np.array(T[k][275:],dtype=np.int64) for k in 'uvw'];R=len(A[0]);P=65521;K=pivots(A[ax],P);W=A[ax][:,K];k=len(K);rng=random.Random(310313);Z=[{},{}];Z0=[{},{}];stats=Counter();H=[];seen=set();start=time.monotonic();
 for repeat in range(a.samples):
    pi=list(range(R));rng.shuffle(pi);B=nmod(W[pi,:].T,P);B,r=B.rref();assert r==k;piv=[next(j for j in range(R) if B[i,j]) for i in range(k)];idx=[pi[t] for t in piv];
    for s in range(k):
       h=tuple(sorted(pi[l] for l in range(R) if B[s,l]));assert h
       if h in seen:continue
       seen.add(h)
       if len(h)>min(A[q].shape[1] for q in sides):continue
       if not all(nmod(A[q][list(h)],P).rank()==len(h) for q in sides):continue
       stats['modular_tight']+=1;rows=[q for q in range(2) if any(v not in Z[q] or len(Z[q][v])>1 for v in h)]
       if not rows:continue
       # A rank decline mod P within a previous exact rational intersection is a valid cheap guide, not the proof.
       active={}
       for C in rows:
          q=sides[C];G=A[q][list(h)].tolist();L=[]
          for v in h:
             if v not in Z[C]:L.append(v);continue
             d=len(Z[C][v]);
             if d<=1:continue
             if nmod(Z0[C][v]+G,P).rank()>len(h):L.append(v)
          if L:active[C]=L
       if not active:continue
       x=fmpq_mat(W[idx,:].tolist()).inv();lam=[F(str(x[j,s])) for j in range(k)];hQ=tuple(j for j,z in enumerate(W.tolist()) if sum(x*y for x,y in zip(z,lam)));
       if h!=hQ:stats['prime_support_false_positive']+=1;continue
       U0=[]
       for C,L in active.items():
          q=sides[C];G=A[q][list(h)].tolist();Y=[]
          for v in L:
             U=intersect(Z[C].get(v),G,v);
             if v in Z[C] and len(U)==len(Z[C][v]):continue
             Y.append([v,len(Z[C][v]) if v in Z[C] else len(G[0]),len(U)]);Z[C][v]=U
             try: Z0[C][v]=[[modv(x,P) for x in w] for w in U]
             except ValueError: Z0[C][v]=[[0]*len(U[0]) for _ in U]
          if Y:U0.append(dict(mode='uvw'[q],reductions=Y))
       if U0:H.append(dict(basis_slots=idx,covector_row=s,ambient_coordinates=K,covector=list(map(str,lam)),support=h,updated=U0))
    if repeat in (99,499,999,1999):print(dict(axis=a.fixed,samples=repeat+1,recorded=len(H),dims=[dict(Counter(len(w) for w in g.values())) for g in Z],elapsed=time.monotonic()-start),flush=True)
 D=[]
 for C,q in enumerate(sides):
    y=[dict(slot=r+275,dimension=len(Z[C][r]) if r in Z[C] else A[q].shape[1],basis=[[str(t) for t in w] for w in Z[C][r]] if r in Z[C] else None) for r in range(R)];D.append(dict(mode='uvw'[q],histogram=dict(Counter(w['dimension'] for w in y)),slots=y))
 print(dict(axis=a.fixed,samples=a.samples,recorded=len(H),dims=[v['histogram'] for v in D],elapsed=time.monotonic()-start),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),fixed_axis=a.fixed,fireup_prime=P,samples=a.samples,unique_modular_contact_masks=len(seen),stats=stats,witnesses=H,factor_subspace_bounds=D,scope='Any Q-valued exact solution with all 275 anchors and all 38 assigned factors in the fixed axis unchanged obeys these linear subspace bounds, with no affine-tangent restriction. Every used support is lifted to a genuine Q covector with exactly the same nonzero positions.'),q,separators=(',',':'));q.write('\n')
if __name__=='__main__':main()
