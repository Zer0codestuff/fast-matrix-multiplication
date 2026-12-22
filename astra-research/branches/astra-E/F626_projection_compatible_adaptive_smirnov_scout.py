#!/usr/bin/env python3
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import contextlib,io,json,math
import numpy as np
from F623_Laurent_automaton_legality import la,Rat,Z,I
with contextlib.redirect_stdout(io.StringIO()):
 from F622_smirnov_masked_border_through_fixed_packets import load
P=Path(__file__).parent
b=4
S=load(P/'../astra-A/tmp/apa/smirnov444-46-352-approx',b)
T=[tuple(tuple(la(dict(x)) for x in f) for f in t) for t in S]
def support(f):return sum(1<<j for j,x in enumerate(f) if x)
base=[tuple(support(f) for f in t) for t in T]
def flag(t,m):
 if any(not x for x in t):return None
 return sum((x==(1<<a))<<(2-g) for g,(x,a) in enumerate(zip(t,m)))
def mat(m):
 M=np.zeros((8,8),dtype=np.int16)
 for q in range(8):
    for t in base:
        f=flag([x&~(1<<a) if q>>(2-g)&1 else x for g,(x,a) in enumerate(zip(t,m))],m)
        if f is not None:M[q,f]+=1
 return M
def root(M):
 X={0}
 while True:
    J=X|{j for i in X for j,c in enumerate(M[i]) if c}
    if J==X:break
    X=J
 X=sorted(X)
 return float(max(abs(np.linalg.eigvals(M[np.ix_(X,X)]))))
def norm(f):
 p=next(y for y in f if y)
 return tuple(z/p for z in f)
def hist(t,m):
 J=[0]*8
 for t0 in t:
    s=flag(tuple(support(f) for f in t0),m)
    if s is not None:J[s]+=1
 return tuple(J)
def project(q,m):
 return [(j,tuple(tuple(Z if q>>(2-g)&1 and i==m[g] else x for i,x in enumerate(f))for g,f in enumerate(t)))
         for j,t in enumerate(T)]
def plus(x,y,t):
 return tuple(a+t*c if c else a for a,c in zip(x,y))
def diffs(q,m):
 D={};X=[(j,t) for j,t in project(q,m) if all(any(f) for f in t)]
 H=hist([t for j,t in X],m)
 for (i,u),(j,v) in combinations(X,2):
    for g in range(3):
       p=next(x for x in u[g] if x)
       zz=next(k for k,x in enumerate(u[g]) if x)
       if not v[g][zz]:continue
       fac=v[g][zz]/p
       if any(fac*x!=y for x,y in zip(u[g],v[g])):continue
       v0=list(v);k,l=[x for x in range(3) if x!=g]
       for k,l in [(k,l),(l,k)]:
          v0[k]=tuple(fac*x for x in v[k]);v0[l]=v[l];v0[g]=u[g]
          C={-a/b for a,b in zip(u[k],v0[k]) if a and b}|{b/a for a,b in zip(u[l],v0[l]) if a and b}
          h0=hist((u,v),m)
          for c in C:
             U=list(u);V=list(v0)
             U[k]=plus(u[k],v0[k],c)
             V[l]=plus(v0[l],u[l],-c)
             h=hist((U,V),m)
             dh=tuple(x-y for x,y in zip(h,h0))
             if any(dh):D.setdefault((i,j,dh),(g,k,l,c.out()))
 return H,D
def opt(m):
 menus=[]
 for q in range(8):
    H,D=diffs(q,m)
    E={H:[]};ops=list(D)
    for i,j,dh in ops:
       for h,seq in list(E.items()):
          if any(i in t[:2] or j in t[:2] for t in seq):continue
          Qq=tuple(a+b for a,b in zip(h,dh));assert all(z>=0 for z in Qq)
          E.setdefault(Qq,seq+[(i,j,D[i,j,dh])])
    menus.append(E)
 v=np.ones(8)
 for k in range(1000):
    M=np.array([min(E,key=lambda r:sum(a*b for a,b in zip(r,v))) for E in menus]);v=np.min(M@v)/v[0] if False else M@v/(M@v)[0]
 M=np.array([min(E,key=lambda r:sum(a*b for a,b in zip(r,v))) for E in menus])
 return root(M),M.tolist(),[menus[i][tuple(r)] for i,r in enumerate(M)],list(map(len,menus))
L=[]
for M in product(range(b*b),repeat=3):
 d=[divmod(m,b) for m in M]
 if any(d[g][1]==d[(g+1)%3][0] for g in range(3)):continue
 A=mat(M);L.append((root(A),M,A.tolist()))
L.sort()
seen=set();out=[]
for ix,(old,m,mt) in enumerate(L):
 H=tuple(tuple(r) for r in mt)
 if H in seen:continue
 seen.add(H)
 ans=opt(m);out.append((old,m,ans))
 print(ix,len(seen),m,old,ans[0],ans[3],flush=True)
 if len(seen)>=30:break
(P/'F626_PROJECTION_COMPATIBLE_ADAPTIVE_SMIRNOV_SCOUT.json').write_text(json.dumps(out,indent=1)+'\n')
