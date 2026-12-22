#!/usr/bin/env python3
"""Independent structure-only replay of E's strict sparse zero-total Pan chart."""
from collections import defaultdict, Counter
from itertools import product, permutations, combinations
from pathlib import Path
from hashlib import sha256
from fractions import Fraction
import json
doc=Path('../astra-E/integral-pan-coupled/SPARSE-ZERO-PAN.md')
assert sha256(doc.read_bytes()).hexdigest()=='af4c3b15b4396ad6e9f4aec914a90a007951aa6b4588194ff8e3ec4540481aba'
# Formal weighted stencil, before padding; triples use all coarse indices independently.
def sym(n):return [(r,n,n,1) for r in range(3)]
def terms(n):
 m=1-n
 return [
 [(0,n,n,-1),(1,m,n,+1),(2,n,m,+1)],
 [(1,n,m,+1),(2,n,n,+1),(0,m,n,+1)],
 [(2,m,n,-1),(0,n,m,+1),(1,n,n,+1)]]
def signature(R):
 r=[p[0]for p in R]
 if len(set(r))<3:return len(set(r))
 f=tuple((a,b)for _,a,b,s in R)
 # Canonicalize by sending mode-A arc to (0,1), leaving the direction of B fixed.
 return ((r[1]-r[0])%3,f)
T=Counter()
few=Counter()
for n in (0,1):
 for z in product(*([sym(n)]*3)):
    f=signature(z)
    if isinstance(f,int):few[f]+=1
    else:T[f]+=Fraction(1,3)
 for z in product(*terms(n)):
    f=signature(z)
    if isinstance(f,int):few[f]+=1
    else:T[f]+=z[0][-1]*z[1][-1]*z[2][-1]
TT={k:str(v)for k,v in T.items()if v}
assert set(TT)=={(1,((a,b),(b,c),(c,a)))for a,b,c in product(range(2),repeat=3)}
assert set(TT.values())=={'1'}
assert few=={1:12,2:72}
def chart(h):
    E={};P={}
    for s,i in product(range(2),range(h+1)):
        if not s:
           E[s,i]=({i-1:1,h+i-1:1} if i else {})
           P[s,i]=({h+i-1:1} if i else {j:-1 for j in range(h)})
        else:
           E[s,i]=({i-1:1} if i else {h+j:1 for j in range(h)})
           P[s,i]=({i-1:-1,h+i-1:1} if i else {})
    L=list(E);weights={i:(-1 if i[0] else 1)for i in L}
    for i,j in product(range(2*h),repeat=2):
       assert sum(P[k].get(i,0)*weights[k]*E[k].get(j,0)for k in L)==(i==j)
    for i in range(2*h):
       assert not sum(weights[k]*E[k].get(i,0)for k in L)
       assert not sum(weights[k]*P[k].get(i,0)for k in L)
    return E,P
def rows(h):
 E,P=chart(h);p0,m0=(0,0),(1,0);d=2*h+2
 def X(i,j,a=0,b=0):return {(a,b,k,l):x*y for k,x in E[i].items()for l,y in P[j].items()}
 def S(*forms):
    q=Counter()
    for c,A in forms:
       for j,v in A.items():q[j]+=c*v
    return {j:v for j,v in q.items()if v}
 def degree(M):return max(map(abs,M.values()),default=0)
 def ktype(t):
    M={};i=1
    for s,r in t:
        if not r:continue
        if r not in M:
            if r!=i:return None
            M[r]=i;i+=1
    return len(M)
 def add(hh,zz,k,L):
    q=1
    for z in L:q*=degree(z)
    H[hh][k]+=q
    if zz==0:return
 H={x:[0,0,0,0]for x in ['sym','rep','diag','mix']}
 skipped=[0,0]; merges=0
 for t in product(E,repeat=3):
    i,j,k=t
    m=ktype(t)
    if m is None:continue
    links=[(i,j),(j,k),(k,i)]
    if (m0,p0) in links:
       assert links.count((m0,p0))==1
       for x,y in links:
          if (x,y)!=(m0,p0):assert not X(x,y)
       continue
    if len(set(t))==3:
       W=S(*[(1,X(x,y))for x,y in links])
       assert degree(W)<=2
       add('sym',1,m,[W,W,W])
    for zz,block in enumerate(terms(0)):
       W=S(*[(sg,X(*links[l],r,c)) for l,r,c,sg in block])
       assert degree(W)<=1
       if zz==0:FF=[]
       FF.append(W)
    add('mix',1,m,FF)
 for i,j in permutations(E,2):
    k=ktype((i,j))
    if k is None:continue
    a,b=([-1,1][int(1-i[0])],[-1,1][int(1-j[0])])
    D=S((b,X(i,i)),(a,X(j,j)));M=S((1,X(i,j)),(1,X(j,i)))
    assert degree(D)<=1
    if a==b:
       assert not(set(D)&set(M))
       F=S((1,D),(a,M))
       assert degree(F)<=1
       rr=[[F,M,M],[M,F,M],[M,M,D]]
    else:rr=[[D,M,M],[M,D,M],[M,M,D]]
    for R in rr:add('rep',1,k,R)
 for i in E:
    k=ktype((i,))
    if k is None:continue
    D=X(i,i);assert degree(D)<=1
    for _ in range(2):add('diag',1,k,[D,D,D])
 return H
E=rows(4)
assert E=={'sym':[0,60,36,8],'rep':[0,48,12,0],'diag':[0,4,0,0],'mix':[0,50,48,8]}
assert rows(5)==E
def count(h):
 def fall(j):return __import__('math').prod(range(h-j+1,h+1))
 H={x:sum(k*fall(j)for j,k in enumerate(r)) for x,r in E.items()}
 return sum([2*H['sym']//3,H['rep'],2*H['diag'],2*H['mix']])
R={h:count(h)for h in [4,5,14,16,19,23]}
assert all(3*n==64*h**3+204*h*h+320*h for h,n in R.items())
assert R[14]**125 < 56**348 # exponent < 2.784
z=dict(source=sha256(doc.read_bytes()).hexdigest(),fine_arc_counts=few,forward_traces=len(TT),counts=E,witnesses=R)
s=json.dumps(z,indent=2)+'\n';p=Path('verify-D1216-E-sparse-zero-pan-structure.json');p.write_text(s);print(sha256(s.encode()).hexdigest(),z)
