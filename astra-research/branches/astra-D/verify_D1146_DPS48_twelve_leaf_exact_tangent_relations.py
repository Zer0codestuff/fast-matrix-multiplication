#!/usr/bin/env python3
"""Lift the 12-leaf sector relation from two conjugate residue roots and recheck all exact cells."""
from collections import Counter
from fractions import Fraction
from math import isqrt,lcm,gcd
from functools import reduce
from itertools import product
from pathlib import Path
src=Path('scout_D1133_DPS48_split_tenth_packet_tangent.py').read_text()
exec(src[:src.index("D=json.loads")])
W=[33,34,35,37,38,39,40,41,43,44,46,47]
S0=[(a,b,c,2*(a//2)+(b%2))for a,b in product(range(4),repeat=2)for c in [2*(a//2)+(b%2)]]
S0=[16*a+4*b+c for a,b,c,_ in S0]
def rr(x,p):
    N=isqrt((p-1)//2)
    a,y=p,x;b,z=0,1
    while abs(y)>N:
      t=a//y;a,y=y,a-t*y;b,z=z,b-t*z
    if not z or abs(z)>N or gcd(y,z)!=1:return None
    h=Fraction(y,z)
    return h if (h.numerator-x*h.denominator)%p==0 else None
def source(sec):
    K=[[[np.array(z,np.int64)for z in V[a][h][sec[a]]]for a in range(3)]for h in W]
    R=[];loc=[]
    for h,y in zip(W,K):
      u,v=[next(j for j,k in enumerate(y[a])if any(k))for a in (1,2)]
      for a,j in product(range(3),range(16)):
         if (a,j) in ((1,u),(2,v)):continue
         L=[y[b]for b in range(3)if b!=a]
         X=[np.outer(*[z[x]for z,x in zip(L,e)])for e in [(0,0),(1,1),(0,1),(1,0)]] if False else None
         P0=np.outer(np.array(L[0])[:,0],np.array(L[1])[:,0])
         P1=np.outer(np.array(L[0])[:,1],np.array(L[1])[:,1])
         P2=np.outer(np.array(L[0])[:,0],np.array(L[1])[:,1])+np.outer(np.array(L[0])[:,1],np.array(L[1])[:,0])
         H=np.zeros((16,16,16,2),np.int64)
         q=[slice(None)]*4;q[a]=j;q[-1]=0;H[tuple(q)]=P0-P1
         q[-1]=1;H[tuple(q)]=P2+P1
         R.append(H.reshape(4096,2));loc.append((h,a,j))
    return np.array(R),loc
def reconstruct(R):
   for p in (65521,1000000009,1000033):
    root=[x for x in range(min(p,2000000))if (x*x-x+1)%p==0][:2] if p<2000000 else []
    if not root:
       from sympy.ntheory.modular import crt
       from sympy import sqrt_mod
       root=[(1+int(x))*pow(2,-1,p)%p for x in sqrt_mod(-3,p,all_roots=True)]
    assert len(root)==2
    # Undo independent normalizations by using one common nonzero coordinate.
    D=[]
    for w in root:
       X=(R[:,:,0]+w*R[:,:,1])%p
       G,r=mod(X.T,p).nullspace()
       if r!=1:return None,1-r
       D.append([int(G[i,0])for i in range(len(R))])
    i=next((i for i in range(len(R))if D[0][i] and D[1][i]),None); assert i is not None
    DD=[[k*pow(v[i],-1,p)%p for k in v]for v in D]
    # Let DD0=A+root0*B and DD1=A+root1*B; reconstruct the two rationals.
    b=[(v-u)*pow(root[1]-root[0],-1,p)%p for u,v in zip(*DD)]
    a=[(u-root[0]*t)%p for u,t in zip(DD[0],b)]
    Q=[(rr(y,p),rr(z,p))for y,z in zip(a,b)]
    if not all(q is not None for t in Q for q in t):continue
    M=lcm(*(q.denominator for t in Q for q in t))
    Q=[tuple(int(q*M)for q in t)for t in Q]
    mx=max(abs(q)for t in Q for q in t)
    if 3*mx*len(R)*np.max(np.abs(R))<2**62:
      X=np.array(Q,np.int64);A,B=X.T@R[:,:,0];C,D=X.T@R[:,:,1]
    else:
      X=np.array(Q,object);A,B=X.T@R[:,:,0].astype(object);C,D=X.T@R[:,:,1].astype(object)
    if np.any(A-D) or np.any(B+C+D):continue
    return (p,root,Q,M),0
   return None,0
O=[]
for i in range(64):
 sec=[i//16,i//4%4,i%4]
 if i not in S0:continue
 R,loc=source(sec);assert len(R)==552
 H,r=reconstruct(R);assert H is not None,(i,r)
 p,roots,Q,M=H
 nz=[(h,a,j,u,v)for (h,a,j),(u,v)in zip(loc,Q)if u or v]
 assert {h for h,a,j,u,v in nz}==set(W)
 print(i,p,M,len(nz),Counter(a for h,a,j,u,v in nz),flush=True)
 O.append(dict(i=i,p=p,roots=roots,integer_scale=M,terms=nz))
X=dict(W=W,exact_pairs_per_relation=4096,results=O)
s=json.dumps(X,separators=(',',':'))+'\n';Path('verify-D1146-DPS48-twelve-leaf-exact-tangent-relations.json').write_text(s)
print(sha256(s.encode()).hexdigest())
