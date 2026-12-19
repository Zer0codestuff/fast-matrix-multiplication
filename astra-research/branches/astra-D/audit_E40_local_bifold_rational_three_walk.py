"""Nonlinear exact Q flip scout in the two-cubic odd LITA local formal patch."""
from collections import defaultdict, Counter
from itertools import product, permutations, combinations
from fractions import Fraction as F
from math import gcd,lcm
from random import Random
from pathlib import Path
import json,sys
import audit_E40_post_cubic_extended_palette as A

def template():
 A.S=3;U=tuple(range(3));P=[]
 for V in (U,(0,2,1)):
  P += [('cube',V,c)for c in(0,1)]+[('tri',V[i:]+V[:i],c)for i in range(3)for c in(0,1)]
 N=P+[('edge',a,s)for a in permutations(U,2)for s in (2,5,7,9)]
 T={t:[A.scalar(t,i,True)for i in U]for t in N};assert all(all(q)for q in T.values())
 R=json.loads(Path('../astra-E/E38-odd-multishear-cubic-pair-identity.json').read_text())
 X=[(A.tag(q['pivot']),{A.tag(k):F(v)for k,v in q['terms']})for q in R];A.subst(T,X,0)
 P=[k for k in P if k in T];r,K=A.pair_rank(A.pairmaps(T,0,2,P));assert r==12
 Y=[(P[max(w)],{P[k]:v for k,v in w.items()})for w in K];A.subst(T,Y,1)
 verts=[sorted({k for t in T.values()for k in t[i]})for i in range(3)]
 ids=[{p:i for i,p in enumerate(V)}for V in verts]
 return None,verts,[canon(F(1),*[{I[k]:v for k,v in z.items()}for I,z in zip(ids,t,strict=True)])for t in T.values()]

def norm(x):
 if not x:return F(0),()
 q=lcm(*(v.denominator for v in x.values()));a=tuple((i,int(q*v))for i,v in sorted(x.items())if v)
 if not a:return F(0),()
 g=gcd(*(z for i,z in a));g=g if a[0][1]>0 else -g
 return F(g,q),tuple((i,z//g)for i,z in a)
def canon(w,*D):
 E=[]
 for d in D:
  c,x=norm(d);w*=c;E.append(x)
 return w,*E
def plus(P,Q,t):
 D={i:F(v)for i,v in P}
 for i,v in Q:D[i]=D.get(i,0)+t*v
 return {i:v for i,v in D.items()if v}
def scalar_choices(P,Q,Z):
 T=dict(P);d=dict(Q);out={F(1),F(-1)}
 out.update(F(-T[i],v)for i,v in Q if i in T)
 for G0 in Z:
  H=dict(G0);I=sorted(T.keys()|d.keys()|H.keys());z=I[0];a=d.get(z,0);b=H.get(z,0);c=-T.get(z,0)
  for i in I[1:]:
   aa,bb,cc=d.get(i,0),H.get(i,0),-T.get(i,0)
   dd=a*bb-b*aa
   if dd:
    t=F(c*bb-b*cc,dd);u=F(a*cc-c*aa,dd)
    if t and u and all(T.get(k,0)+t*d.get(k,0)==-u*H.get(k,0)for k in I):out.add(t)
    break
 return out
def move(P,Q,g,orient,t):
 a,b=(g+orient)%3+1,(g+3-orient)%3+1;X=list(P);Y=list(Q)
 X[a]=plus(P[a],Q[a],t);Y[b]=plus(Q[b],P[b],-t*P[0]/Q[0])
 return canon(X[0],*[dict(z)for z in X[1:]]),canon(Y[0],*[dict(z)for z in Y[1:]])
def line_match(P,Q,V):
 a,b,c=dict(P),dict(Q),dict(V);J=sorted(a.keys()|b.keys()|c.keys())
 x=next((x for x in J if a.get(x,0) or b.get(x,0)),None)
 if x is None:return
 y=next((y for y in J if a.get(x,0)*b.get(y,0)!=a.get(y,0)*b.get(x,0)),None)
 if y is None:return
 d=a.get(x,0)*b.get(y,0)-a.get(y,0)*b.get(x,0)
 u=F(c.get(x,0)*b.get(y,0)-c.get(y,0)*b.get(x,0),d)
 v=F(a.get(x,0)*c.get(y,0)-a.get(y,0)*c.get(x,0),d)
 return (u,v) if u and v and all(u*a.get(j,0)+v*b.get(j,0)==c.get(j,0)for j in J)else None
def triples(T,groups):
 for a,G in enumerate(groups,1):
  for key,m in G.items():
   for i,j in combinations(m,2):
    for b in range(1,4):
     if b==a:continue
     h=6-a-b
     for k,V in enumerate(T):
      if k==i or k==j or V[a]==key:continue
      z=line_match(T[i][b],T[j][b],V[b])
      if z is None:continue
      R={i:z[0],j:z[1],k:F(1)}
      D=plus(key,V[a],1)
      for p in (i,j,k):
       P=[]
       for q,w in R.items():
        X=list(T[q][1:]);w0=T[q][0]
        if q==p:
         X[a-1]=D;X[b-1]=V[b];w0/=w
        else:X[h-1]=plus(T[q][h],T[p][h],-w*T[p][0]/R[p]/w0)
        P.append(canon(w0,*[dict(x)for x in X]))
       yield (i,j,k),P,('triple',a,b,p)
def pair_reduce(T):
 for h in range(3):
  a,b=(h+1)%3+1,(h+2)%3+1
  Z=[{(i,j):p*q for (i,p),(j,q) in product(t[a],t[b])}for t in T]
  E={}
  for k,R in enumerate(Z):
   D0={i:q%65521 for i,q in R.items() if q%65521}
   while D0:
    j=min(D0);c=D0[j]
    if j not in E:
      d=pow(c,-1,65521);E[j]={i:q*d%65521 for i,q in D0.items()};break
    for i,v in E[j].items():
     q=(D0.get(i,0)-c*v)%65521
     if q:D0[i]=q
     else:D0.pop(i,None)
   else:break
  if len(E)==len(T):continue
  r,Rs=A.pair_rank(Z)
  if Rs:
   R=Rs[0];p=max(R)
   O=[]
   for i,t in enumerate(T):
    if i==p:continue
    D0=list(t[1:])
    if i in R:D0[h]=plus(t[h+1],T[p][h+1],-R[i]*T[p][0]/R[p]/t[0])
    q=canon(t[0],*[dict(z)for z in D0])
    if q[0]:O.append(q)
   return O,('pair',h,sorted(R))
def exact(T):
 Z=defaultdict(F)
 for w,*E in T:
  for U in product(*E):
   ij=tuple(i for i,v in U);v=U[0][1]*U[1][1]*U[2][1];Z[ij]+=w*v
 return {k:v for k,v in Z.items()if v}
def run(n,seed):
 _,verts,B=template();print('base',len(B),list(map(len,verts)),flush=True);target=exact(B);assert not pair_reduce(B)
 R=Random(seed);T=B.copy();best=1<<62;N=set()
 def win(S,info):
    assert len(S)<len(B) and exact(S)==target
    Q=dict(terms=[(str(w),*t)for w,*t in S],vars=verts,move=info,rank=len(S))
    Path('audit_E40_local_bifold_rational_walk_WIN.json').write_text(json.dumps(Q,indent=2)+'\n')
    print('WIN',len(S),info,flush=True);raise SystemExit(0)
 for k in range(n):
    if k and k%400==0:T=B.copy()
    Z=tuple(sorted(T));N.add(Z)
    g=[Counter(t[h]for t in T)for h in range(1,4)];cost=sum(sum(len(t[h])for h in range(1,4))for t in T)
    if cost<best:best=cost;print('best local linears',cost,'at',k,flush=True)
    if k%11==0:
       d=pair_reduce(T)
       if d:win(*d)
    if k%100==0:print(k,'visited',len(N),flush=True)
    C=[]
    for i,j in combinations(range(len(T)),2):
     h0=[h for h in range(3)if T[i][h+1]==T[j][h+1]]
     if len(h0)>=2:
      u,v=[T[z]for z in (i,j)];h=next((k for k in range(3)if k not in h0),0)
      P=list(u[1:]);P[h]=plus(u[h+1],v[h+1],v[0]/u[0])
      w=canon(u[0],*[dict(z)for z in P]);win([t for q,t in enumerate(T)if q not in (i,j)]+([w]if w[0]else []),('literal',i,j))
     if not h0:continue
     h=h0[0]
     for o in (1,2):
      a,b=(h+o)%3+1,(h+3-o)%3+1
      opts=scalar_choices(T[i][a],T[j][a],g[a-1])
      opts.update(-t*T[j][0]/T[i][0]for t in scalar_choices(T[j][b],T[i][b],g[b-1]))
      for t in opts:
       if not t:continue
       P,Q=move(T[i],T[j],h,o,t)
       if not P[0]or not Q[0]:win([x for k,x in enumerate(T)if k not in (i,j)]+[x for x in (P,Q)if x[0]],('zero',i,j,h,o,str(t)))
       if max(abs(x)for t0 in (P,Q)for d in t0[1:]for j0,x in d)>255:continue
       if max(P[0].denominator,Q[0].denominator)>256:continue
       W=T.copy();W[i],W[j]=P,Q;v=tuple(sorted(W))
       if v in N:continue
       gc=sum(g[h0-1][x[h0]] for h0 in (1,2,3)for x in (P,Q))-sum(g[h0-1][x[h0]]for h0 in (1,2,3)for x in (T[i],T[j]))
       c=sum(len(q)for x in (P,Q)for q in x[1:])-sum(len(q)for x in (T[i],T[j])for q in x[1:])
       z=R.random()*12+gc*2-c*0.9
       C.append((z,v,W))
    if k%4==0 or not C:
      H=[defaultdict(list)for h in range(1,4)]
      for j,t in enumerate(T):
       for h in range(1,4):H[h-1][t[h]].append(j)
      for idx,P,note in triples(T,H):
       if any(not t[0]for t in P):win([x for k,x in enumerate(T)if k not in idx]+[t for t in P if t[0]],note)
       if max(abs(x)for t0 in P for d in t0[1:]for j0,x in d)>255 or max(t[0].denominator for t in P)>256:continue
       V=T.copy()
       for j,t0 in zip(idx,P,strict=True):V[j]=t0
       v=tuple(sorted(V))
       if v in N:continue
       gc=sum(g[h0-1][x[h0]] for h0 in (1,2,3)for x in P)-sum(g[h0-1][T[j][h0]]for h0 in (1,2,3)for j in idx)
       c=sum(len(q)for x in P for q in x[1:])-sum(len(q)for j in idx for q in T[j][1:])
       z=R.random()*12+gc*2-c*0.9+2
       C.append((z,v,V))
    if not C:T=B.copy();continue
    _,_,T=max(C,key=lambda x:x[0])
    if k%50==0:assert exact(T)==target
 print('finished',n,len(N),best,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
