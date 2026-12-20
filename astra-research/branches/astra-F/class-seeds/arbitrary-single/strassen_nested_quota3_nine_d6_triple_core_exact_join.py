#!/usr/bin/env python3
"""Independent finite endpoint join for all eight F115 cells, with complete singleton fibers."""
import json
from itertools import product,combinations
from functools import lru_cache
from collections import Counter
from pathlib import Path
from strassen_nested_quota3_nine_code_utility import xor,bits,rank
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines()]
F=D[:7];G=[list(zip(row[::3],row[1::3],row[2::3])) for row in D[8:]]
def dy(a,b,n=4):return xor(b<<(n*i) for i in bits(a))
def tn(a,b,c):return dy(dy(a,b,16),c,16)
def echelon(A):
 B={};ind=[]
 for j,a in enumerate(A):
  x=a;v=1<<j
  while x:
   k=x.bit_length()-1
   if k not in B:B[k]=(x,v);ind.append(a);break
   y,w=B[k];x^=y;v^=w
 return B,ind
def reduce(B,x):
 y=0
 for k,(b,w) in sorted(B.items(),reverse=True):
  if x>>k&1:x^=b;y^=w
 return x,y
Out,_=echelon([dy(a,b) for a,b,c in F]);assert len(Out)==7
keep=[k for k in range(16) if k not in Out]
OG=[[reduce(Out,dy(a,b)) for b in range(16)] for a in range(16)]
M=[[sum(((z>>k)&1)<<i for i,k in enumerate(keep)) for z,c in p] for p in OG]
@lru_cache(None)
def point(p):
 a,b=p;L=0;K=[0]*7
 for i,j in product(range(4),repeat=2):
  u=(a>>(4*i))&15;v=(b>>(4*j))&15
  L|=M[u][v]<<(9*(4*i+j))
  for e in bits(OG[u][v][1]):K[e]|=1<<(4*i+j)
 return L,tuple(K)
N={};W0=[]
for e,(a,b,c) in enumerate(F):
 for u,v in product(range(1,16),repeat=2):
  p=(dy(u,a),dy(v,b))
  assert p not in N and not point(p)[0]
  p0=dy(u,v);N[p]=(e,p0);W0.append(p)
assert len(N)==1575
@lru_cache(None)
def fiber(t):
 if not t:return tuple(W0)
 U=[[t>>(9*(4*i+j))&511 for j in range(4)] for i in range(4)]
 i0,j0=next((i,j) for i,j in product(range(4),repeat=2) if U[i][j])
 S=set()
 for a0,b0 in product(range(1,16),repeat=2):
  if M[a0][b0]!=U[i0][j0]:continue
  A=[tuple(a for a in range(16) if M[a][b0]==U[i][j0]) if i!=i0 else (a0,) for i in range(4)]
  B=[tuple(b for b in range(16) if M[a0][b]==U[i0][j]) if j!=j0 else (b0,) for j in range(4)]
  for ua in product(*A):
   C=[tuple(b for b in B[j] if all(M[a][b]==U[i][j] for i,a in enumerate(ua))) for j in range(4)]
   for ub in product(*C):
    p=(sum(a<<(4*i) for i,a in enumerate(ua)),sum(b<<(4*j) for j,b in enumerate(ub)))
    assert point(p)[0]==t
    S.add(p)
 return tuple(sorted(S))
XG=[]
for T in G:
 L=[dy(a,b) for a,b,c in T]
 XG.append({xor(L[j] for j in bits(m)):m for m in range(128)})
assert all(len(R)==128 for R in XG)
def intersections(*a):return tuple(__import__('functools').reduce(int.__and__,x) for x in zip(*a,strict=True))
def extend(S,v):return S|xor(1<<(i^v) for i in bits(S))
def terms_disjoint(*P): 
 T=sum((list(a) for a in P),[])
 return len({a for a,b in T})==len({b for a,b in T})==len(T)
def read(input, k):
 A={}
 for l in open(input):
  h,*t=l.split();v=list(map(int,t))
  if h=='profile':
   foot=tuple(v[:7]);weight=v[7];A[foot]=(weight,[])
  else:
   pts=tuple(zip(v[:2*k:2],v[1:2*k:2]));lam=tuple(v[2*k:-7]);gau=tuple(v[-7:])
   assert len(pts)==k and len(lam)==k-1 and all(gau)
   A[foot][1].append((pts,lam,gau))
 return A
U=read('strassen_nested_quota3_nine_d6_triple_core_anchors_m0.txt',3)
V=read('strassen_nested_quota3_nine_d6_core_pairs_m0.txt',2)
I={tuple(f):i for i,f,w,d,s in json.load(open('strassen_nested_quota3_nine_d6_filtered_geometry_m0.json'))['orbits']}
C={}
for i,c,w in json.load(open('strassen_nested_quota3_nine_d6_triple_core_live_m0.json'))['cells']:C.setdefault(i,set()).add(c)
result=[]
for foot,(w,Triples) in U.items():
 i=I[foot];assert V[foot][0]==w
 O=[(e,p) for e in range(7) for p in bits(foot[e])]
 H0=[dy(F[e][2],p) for e,p in O];_,H=echelon(H0);B0,_=echelon(H);assert len(H)==6 and len(O)==10
 E0={(e,p):reduce(B0,a)[1] for (e,p),a in zip(O,H0,strict=True)}
 req=[]
 inds=[]
 for e in range(7):
  Z=[E0[e,p] for p in bits(foot[e])]
  Y=[0]*(1<<len(Z))
  for v in range(1,64):Y[sum(((u&v).bit_count()%2)<<j for j,u in enumerate(Z))]|=1<<v
  req.append(Y)
  L=[]
  for g,T in enumerate(G):
   R={c:j for j,(a,b,c) in enumerate(T)}
   L.append([R[p] for p in bits(foot[e])] if set(bits(foot[e]))<=R.keys() else None)
  inds.append(L)
 @lru_cache(None)
 def local(e,z):
  masks=[0]*64
  for g in range(36):
   q=inds[e][g]
   if q is None or z not in XG[g]:continue
   m=XG[g][z];r=sum(((m>>j)&1)<<b for b,j in enumerate(q))
   for v in bits(req[e][r]):masks[v]|=1<<g
  return tuple(masks)
 def cross(pts,Gm,span):
  a=[point(p) for p in pts]
  if xor(q for q,k in a):return None
  L=[local(e,xor(k[e] for q,k in a)) for e in range(7)]
  can=(1<<64)-1 ^ span
  for e in sorted(range(7),key=lambda j:-foot[j].bit_count()):
   can &= sum((1<<v) for v in bits(can) if Gm[e]&L[e][v])
   if not can:return None
  v=next(bits(can));g=intersections(Gm,tuple(L[e][v] for e in range(7)))
  assert all(g)
  return v,tuple(next(bits(m)) for m in g)
 def literal_witness(code,pts,rels,gau):
  assert len(pts)==9 and len(rels)==6 and rank(v for u,v in rels)==6
  swap=lambda a:sum(1<<(4*(j%4)+j//4) for j in bits(a))
  ext=[(swap(a),swap(b),0) for a,b in pts]
  tab={xor(rels[j][1] for j in bits(u)):xor(rels[j][0] for j in bits(u)) for u in range(64)}
  assert len(tab)==64
  for j in range(16):
   v=sum(((h>>j)&1)<<k for k,h in enumerate(H))
   for t in bits(tab[v]):
    a,b,c=ext[t];ext[t]=(a,b,c|(1<<j))
  assert len(ext)==9 and all(c for a,b,c in ext)
  T=[(dy(a,x),dy(b,y),dy(c,z)) for e,(a,b,c) in enumerate(F) for x,y,z in G[gau[e]]]
  Pa,_=echelon([dy(a,b,16) for a,b,c in T]);assert len(Pa)==49
  corr=[0]*49
  for a,b,c in ext:
   _,r=reduce(Pa,dy(a,b,16))
   for j in bits(r):corr[j]^=c
  ans=ext+[(a,b,c^corr[j]) for j,(a,b,c) in enumerate(T) if c^corr[j]]
  assert len(ans)<=48
  assert xor(tn(*t) for t in ans)==xor(tn(*t) for t in T)
  canonical=0
  layout=lambda a,b:1<<(4*(2*(a//2)+(b//2))+2*(a%2)+(b%2))
  for a,b,c in product(range(4),repeat=3):
   canonical^=tn(layout(a,b),layout(b,c),layout(c,a))
  assert xor(tn(*t) for t in T)==canonical
  from pair49_shrink import shape,goal,rank1,residual,member,system_cols,jacobian
  def unshuffle(m):
   return sum(1<<(4*(2*((j//4)//2)+(j%4)//2)+2*((j//4)%2)+(j%4)%2) for j in bits(m))
  standard=[tuple(unshuffle(v) for v in x) for x in ans]
  assert xor(rank1(*x,shape) for x in standard)==goal
  mod4=member(system_cols(jacobian(standard,shape)),residual(standard,shape,goal))
  Path(f'strassen_nested_quota3_nine_d6_exact_join_g{i}_c{code}_witness.json').write_text(json.dumps({'terms_mod2':ans,'terms_mod2_row_major_trace':standard,'mod4_compatible':mod4,'gauges':gau,'foot':foot,'rels':rels})+'\n')
 def grouped(T):
  pts,l,g=T;S=extend(extend(1,l[0]),l[1])
  out=[]
  for p,ls,h in V[foot][1]:
   if S>>ls[0]&1 or not terms_disjoint(pts,p):continue
   q=intersections(g,h)
   if all(q):
    Q=point(p[0])[0];assert point(p[1])[0]==Q
    out.append((p,ls[0],q,Q))
  return S,out
 Cache=[grouped(T) for T in Triples]
 for code in sorted(C[i]):
  stats=Counter();hit=False
  if code in (43,45):
   for j,T in enumerate(Triples):
    pts,l,g=T;S,A=Cache[j]
    targ=point(pts[0])[0] if code==45 else 0
    for z in combinations(A,3):
     stats['raw']+=1
     p0,p1,p2=(r[0] for r in z);u0,u1,u2=(r[1] for r in z)
     if xor(q[3] for q in z)!=targ or not terms_disjoint(p0,p1,p2):continue
     W=S
     for u in (u0,u1,u2):
      if W>>u&1:break
      W=extend(W,u)
     if W.bit_count()!=32:continue
     q=intersections(*(r[2] for r in z))
     if not all(q):continue
     stats['exact_cross']+=1
     R=(p0[0],p1[0],p2[0])+((pts[0],) if code==45 else ())
     t=cross(R,q,W)
     if t is not None:
      v,gau=t
      rel=[(3,l[0]),(5,l[1]),(24,u0),(96,u1),(384,u2),(8|32|128|(1 if code==45 else 0),v)]
      literal_witness(code,pts+p0+p1+p2,rel,gau);hit=True;break
    if hit:break
  elif code==34:
   for j,k in combinations(range(len(Triples)),2):
    a,l,g=Triples[j];b,m,h=Triples[k];stats['raw_triples']+=1
    if not terms_disjoint(a,b) or rank((*l,*m))!=4:continue
    q=intersections(g,h)
    if not all(q):continue
    S=1
    for u in (*l,*m):S=extend(S,u)
    for p,u,r,_ in Cache[j][1]:
     stats['raw_pairs']+=1
     if S>>u&1 or not terms_disjoint(b,p):continue
     qs=intersections(q,r)
     if not all(qs):continue
     W=extend(S,u);K=(a[0],b[0],p[0])
     for p0 in fiber(xor(point(t)[0] for t in K)):
      stats['raw_singletons']+=1
      if not terms_disjoint(a,b,p,(p0,)):continue
      Gm=list(qs)
      if p0 in N:
       e,z=N[p0]
       Gm[e]&=sum(1<<g0 for g0 in bits(Gm[e]) if z not in XG[g0])
       if not Gm[e]:continue
      stats['exact_cross']+=1
      t=cross(K+(p0,),Gm,W)
      if t is not None:
       v,gau=t
       rel=[(3,l[0]),(5,l[1]),(24,m[0]),(40,m[1]),(192,u),(1|8|64|256,v)]
       literal_witness(code,a+b+p+(p0,),rel,gau);hit=True;break
     if hit:break
    if hit:break
  else:raise ValueError(code)
  print(i,code,'weight',w,'hit',hit,dict(stats),flush=True)
  result.append({'geom':i,'code':code,'weight':w,'sat':hit,'trials':stats})
Path('strassen_nested_quota3_nine_d6_triple_core_exact_join.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
