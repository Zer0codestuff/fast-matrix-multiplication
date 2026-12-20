#!/usr/bin/env python3
"""Complete joins for occupancy 4+1, on finished center/line template files only."""
import argparse,json,re
from collections import defaultdict,Counter
from pathlib import Path
from itertools import combinations,product
from strassen_nested_quota3_nine_code_utility import xor,bits,rank
p=argparse.ArgumentParser();p.add_argument('stem');args=p.parse_args();stem=args.stem
S=lambda x:Path(stem+'_'+x+'_m0.txt')
D={tuple(f):(i,w) for i,f,w,*_ in json.load(open('strassen_nested_quota3_nine_d6_filtered_geometry_m0.json'))['orbits']}
M={i:j for i,j,w in (map(int,l.split()) for l in open('strassen_nested_quota3_nine_d6_center_swap_m0.txt'))}
CC=defaultdict(set)
for i,w,c,m,y in (map(int,l.split()) for l in open('strassen_nested_quota3_nine_d6_incidence_embeddings_rank4_line_m0.txt')):
 if y:CC[i].add(c)
C=defaultdict(set);L=defaultdict(set);closed=[set(),set()]
def mk(p,q,m):return min(p,q),max(p,q),m
for j,k in enumerate(('template','line')):
 for l in S(k).open():
  if l.startswith('result '):
   t=l.split();f=tuple(map(int,t[1:8]));assert D[f][1]==int(t[8]);assert ' complete 0 ' not in l
   assert f not in closed[j] and ' complete 1 ' in l;closed[j].add(f)
  elif l.startswith(k+' '):
   a=list(map(int,l.split()[1:]));f=tuple(a[:7]);g=tuple(a[-7:]);assert len(g)==7 and all(g)
   if j==0:
    x,y,z,t,s,u,v,w=a[7:-7]
    if x>y:w^=u
    if z>t:w^=v
    C[f].add((tuple(sorted((mk(x,y,u),mk(z,t,v)))),s,w,g))
   else:
    x,y,z,t,v,w,a0,a1,a2,m=a[7:-7]
    for i,j0,k0 in ((x,y,a0),(z,t,a1),(v,w,a2)):
     if i>j0:m^=k0
    L[f].add((tuple(sorted((mk(x,y,a0),mk(z,t,a1),mk(v,w,a2)))),m,g))
  else:raise ValueError(l)
assert set(C)<=closed[0] and set(L)<=closed[1] and closed[1]<=closed[0]

G0=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')]
F=G0[:7];G=[list(zip(row[::3],row[1::3],row[2::3])) for row in G0[8:]]
def dy(a,b,n=4):return xor(b<<(n*i) for i in bits(a))
def tn(a,b,c):return dy(dy(a,b,16),c,16)
def basis(X):
 R={};B=[]
 for i,x in enumerate(X):
  if not x:continue
  y=1<<i
  while x:
   m=x.bit_length()-1
   if m not in R:R[m]=(x,y);B.append(i);break
   z,u=R[m];x^=z;y^=u
 return R,B
def reduce(R,x):
 v=0
 for j,(b,u) in sorted(R.items(),reverse=True):
  if x>>j&1:x^=b;v^=u
 return x,v

def verify(f,pts,rels,gmask,code):
 # Match the raw ten selected columns and solve the dual relation/coordinate map in GF(2).
 if len(set(pts))!=9:return None
 H=[dy(F[e][2],v) for e in range(7) for v in bits(f[e])];assert len(H)==10
 BR,J=basis(H);assert len(J)==6
 H0=[H[j] for j in J];J0=[reduce(BR,h)[1] for h in H]
 image=[sum(((a&m).bit_count()%2)<<j for j,a in enumerate(J0)) for m in range(1024) if not any((m>>i)&1 for i in range(10) if i not in J)]
 assert len(set(image))==64
 ev={u:sum(((u>>j)&1)<<i for i,j in enumerate(J)) for u in image}
 assert all(v in ev for m,v in rels)
 rr=[(m,ev[v]) for m,v in rels];assert rank(v for m,v in rr)==6
 output=[0]*9
 for j in range(16):
  z=sum(((h>>j)&1)<<i for i,h in enumerate(H0))
  sol=next(u for u in range(64) if xor(rr[i][1] for i in bits(u))==z)
  for i in bits(xor(rr[i][0] for i in bits(sol))):output[i]|=1<<j
 sw=lambda a:sum(1<<(4*(j%4)+j//4) for j in bits(a))
 gs=[next(bits(g)) for g in gmask]
 es=[(sw(a>>16),sw(a&65535),c) for a,c in zip(pts,output,strict=True)]
 assert all(c for a,b,c in es)
 T=[(dy(a,x),dy(b,y),dy(c,z)) for e,(a,b,c) in enumerate(F) for x,y,z in G[gs[e]]]
 R,_=basis([dy(a,b,16) for a,b,c in T]);assert len(R)==49
 co=[0]*49
 for a,b,c in es:
  _,w=reduce(R,dy(a,b,16))
  for j in bits(w):co[j]^=c
 terms=es+[(a,b,c^d) for (a,b,c),d in zip(T,co,strict=True) if c!=d]
 A=lambda a,b:1<<(4*(2*(a//2)+(b//2))+2*(a%2)+(b%2))
 oracle=xor(tn(A(a,b),A(b,c),A(c,a)) for a,b,c in product(range(4),repeat=3))
 assert len(terms)<=48 and xor(tn(*t) for t in terms)==xor(tn(*t) for t in T)==oracle
 return {'foot':f,'code':code,'gauges':gs,'terms_mod2_nested':terms}

ans=[]
for f in sorted(closed[0]):
 i,w=D[f];codes=CC[i]&CC[M[i]];ctr=sorted(C[f]);Li=sorted(L[f]);stats=Counter()
 if 52 in codes:
  I=defaultdict(list)
  for A,s,u,g in ctr:I[s].append((A,u,g))
  hit=None
  for s,P in I.items():
   if hit:break
   for (A,z,g),(B,u,h) in combinations(P,2):
    stats['pair']+=1
    pts=tuple(x for a,b,v in (*A,*B) for x in (a,b))+(s,)
    if len(set(pts))!=9:continue
    Gm=tuple(a&b for a,b in zip(g,h,strict=True))
    if not all(Gm):continue
    aa=[v for a,b,v in (*A,*B)];rs=list(zip((3,12,48,192),aa))+[(1^4^256,z),(16^64^256,u)]
    if rank(v for _,v in rs)<6:continue
    hit=verify(f,pts,rs,Gm,52);assert hit;break
  ans.append({'geom':i,'weight':w,'code':52,'center_templates':len(ctr),'pair_tests':stats['pair'],'witness':hit})
 if 48 in codes and f in closed[1]:
  I=defaultdict(list)
  for A,m,g in Li:
   for e in A:I[e].append((A,m,g))
  hit=None
  for P,s,z,g in ctr:
   if hit:break
   for j in range(2):
    c,b=P[j],P[j^1]
    for A,u,h in I[c]:
     stats['line']+=1
     pts=tuple(x for a,b0,v in (*A,b) for x in (a,b0))+(s,)
     if len(set(pts))!=9:continue
     Gm=tuple(a&b for a,b in zip(g,h,strict=True))
     if not all(Gm):continue
     aa=[v for a,b0,v in (*A,b)]
     k=A.index(c);rs=list(zip((3,12,48,192),aa))+[(1^4^16,u),((1<<(2*k))^64^256,z)]
     if rank(v for _,v in rs)<6:continue
     hit=verify(f,pts,rs,Gm,48);assert hit;break
    if hit:break
  ans.append({'geom':i,'weight':w,'code':48,'center_templates':len(ctr),'line_templates':len(Li),'line_tests':stats['line'],'witness':hit})
for a in ans:print(a,flush=True)
Path(stem+'_four_double_m0.json').write_text(json.dumps(ans,separators=(',',':'))+'\n')
