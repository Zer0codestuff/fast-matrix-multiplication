#!/usr/bin/env python3
from pathlib import Path
from itertools import product,combinations,permutations
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict,Counter
import json,random
from F616_fractional_projection_cut_saturated import coords,marker,Wt
P=Path(__file__).parent
PR=65521
def witness(M,k,p=PR):
 if len(M)<k or len(M[0])<k:return None
 B=[[b%p for b in a] for a in M]
 O=list(range(len(B)));J=[]
 for j in range(len(B[0])):
  i=next((i for i in range(len(J),len(B)) if B[i][j]),None)
  if i is None:continue
  r=len(J);B[i],B[r]=B[r],B[i];O[i],O[r]=O[r],O[i];J.append(j)
  q=pow(B[r][j],-1,p)
  for i in range(r+1,len(B)):
    if B[i][j]:
     z=B[i][j]*q%p;B[i]=[(a-z*b)%p for a,b in zip(B[i],B[r])]
  if len(J)==k:return tuple(sorted(O[:k])),tuple(J)
 return None
def det(M):
 M=[a[:] for a in M];pv=1;n=len(M);sg=1
 for j in range(n-1):
   if not M[j][j]:
      i=next((i for i in range(j+1,n) if M[i][j]),None)
      if i is None:return 0
      M[i],M[j]=M[j],M[i];sg=-sg
   q=M[j][j]
   for i in range(j+1,n):
       for k in range(j+1,n):
          x=M[i][k]*q-M[i][j]*M[j][k]
          assert x%pv==0
          M[i][k]=x//pv
       M[i][j]=0
   pv=q
 return sg*M[-1][-1]
def plus(A,i,j,v):
 if v:A[i][j]+=v
def get_proj(S,u0,k,flag):
 U=[tuple(i for i in range(4) if (s>>i)&1) for s in u0]
 assert all(q for q in U)
 V=[g for g in range(3) if not flag>>(2-g)&1]
 g=V[0] if V else None
 G=((tuple(marker[j] if j!=g else i for j in range(3))) for i in U[g]) if V else [marker]
 G=list(G);K=len(G);Bs=[]
 for x,y,z in permutations(range(3)):
    if len(U[x])<3:continue
    for keep in combinations(U[x],3):
      remain=tuple(set(U[x])-set(keep))
      for vec in ([(0,0,0),(1,1,1),(1,2,-1),(0,1,1)] if remain else [(0,0,0)]):
        X={a:tuple(int(j==i) for j in range(3)) for i,a in enumerate(keep)}
        if remain:X[remain[0]]=vec
        O=[list(product(range(3),U[y])),list(product(combinations(range(3),2),U[z]))]
        if min(map(len,O))<k:continue
        pos={a:i for i,a in enumerate(O[1])}
        def zero():return [[0]*len(O[0]) for _ in O[1]]
        def delta(A,p):
          for j,(f,t) in enumerate(O[0]):
            if t!=p[y]:continue
            for i,c in enumerate(X[p[x]]):
              if i!=f and c:A[pos[(tuple(sorted((i,f))),p[z])]][j]+=c*(1 if i<f else -1)
        A=zero()
        for a in S:delta(A,a)
        E=[]
        for a in G:
           B=zero();delta(B,a);E.append(B)
        Bs.append((A,E,[x,y,z,keep,vec]))
 return Bs,G
def polys(A,B,I,J,K):
 def D(x):
    return det([[A[i][j]+sum(a*bb[i][j] for a,bb in zip(x,B) if a) for j in J] for i in I])
 z=[0]*K;p0=D(z)
 unit=[];sq=[]
 for j in range(K):
    z[j]=1;jp=D(z);z[j]=-1;jm=D(z);z[j]=0
    assert (jp-jm)%2==0 and (jp+jm)%2==0
    unit.append((jp-jm)//2);sq.append((jp+jm)//2-p0)
 p=[]
 for i,j in combinations(range(K),2):
    z[i]=z[j]=1; p.append(D(z)-p0-unit[i]-unit[j]-sq[i]-sq[j]);z[i]=z[j]=0
 return (p0,*unit,*sq,*p)
def echelon(A):
 B={}
 for v in A:
    a=list(map(Q,v))
    for k,b in sorted(B.items()):
        z=a[k]
        if z:a=[x-z*y for x,y in zip(a,b)]
    if not any(a):continue
    k=next(i for i,x in enumerate(a) if x);B[k]=[x/a[k] for x in a]
 for k,a in sorted(B.items(),reverse=True):
    for e in B:
        if e>=k:continue
        b=B[e];z=b[k]
        if z:B[e]=[x-z*y for x,y in zip(b,a)]
 return B
def isolate(Ps,K):
 B=echelon(Ps)
 ones=[i for i,r in B.items() if sum(bool(x) for x in r)==1]
 # Vanishing of a forced nonzero constant already impossible, or variables
 # forced zero by the actual linear/square consequences.
 if 0 in ones:return list(range(K))
 forced={((i-1)%K) for i in ones if 1<=i<=2*K}
 while True:
    M={}
    for i in forced:M.update({1+i:0,1+K+i:0})
    for j,(a,b) in enumerate(combinations(range(K),2)):
       if a in forced or b in forced:M[1+2*K+j]=0
    R=echelon([[x if i not in M else 0 for i,x in enumerate(r)] for r in Ps])
    O=[i for i,r in R.items() if sum(bool(x) for x in r)==1]
    if 0 in O:return list(range(K))
    F=forced|{((i-1)%K) for i in O if 1<=i<=2*K}
    if F==forced:return sorted(F)
    forced=F
def check(s,f):
 P0=(s>>8,s>>4&15,s&15)
 S=[a for a in coords if all(f0>>z&1 for z,f0 in zip(a,P0))]
 k=2*len(S)-1
 Bs,G=get_proj(S,P0,k,f);n=len(G);want=[];seen=set();R=random.Random(632)
 samples=[tuple(int(i==j) for i in range(n)) for j in range(n)]
 samples+=list(product(range(-1,2),repeat=n))
 samples+= [tuple(R.randrange(-4,5) for i in range(n)) for _ in range(20)]
 for j,(A,E,tag) in enumerate(Bs):
    for u in samples:
      if not any(u):continue
      M=[[x+sum(a*E[t][i][k0] for t,a in enumerate(u) if a) for k0,x in enumerate(y)] for i,y in enumerate(A)]
      q=witness(M,k)
      if q is None or (j,q) in seen:continue
      seen.add((j,q))
      I,J=q;p=polys(A,E,I,J,n)
      z=sum(a*b for a,b in zip(p,[1,*u,*(x*x for x in u),*(x*y for x,y in combinations(u,2))]))
      assert z!=0
      want.append(dict(tag=tag,row=I,col=J,poly=p))
      got=isolate([x['poly'] for x in want],n)
      if len(got)==n:return dict(s=s,flag=f,ghost=G,forced=got,P=want)
 return dict(s=s,flag=f,ghost=G,forced=isolate([x['poly'] for x in want],n),P=want)
if __name__=='__main__':
 R=json.loads((P/'F629_EXACT_TORUS_PRICE_CUT.json').read_text())
 D=json.loads((P/'F628_EXACT_NO_LOOKAHEAD_ARBITRARY_HISTOGRAMS.json').read_text())
 D={r['s']:r['flags'] for r in D}
 T=[]
 for s,r,A in R:
  for f in sorted({f for a in A for j,f in enumerate(D[s]) if a[j] and f.bit_count()>1}):
    v=check(s,f);T.append(v)
    print(s,f,len(v['forced']),len(v['ghost']),len(v['P']),flush=True)
 f=P/'F630_EXACT_SINGLE_GHOST_KOSZUL_MINORS.json'
 f.write_text(json.dumps(T,separators=(',',':'))+'\n')
 print('complete',Counter((len(v['forced']),len(v['ghost'])) for v in T))
