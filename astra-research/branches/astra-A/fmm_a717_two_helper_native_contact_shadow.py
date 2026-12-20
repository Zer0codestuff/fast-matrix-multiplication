"""Classify two-helper raw contacts and test a one-product helper remainder exactly."""
import json,glob,itertools,collections
from pathlib import Path
F=json.load(open('FMM-A693-dyad-one-wing-independent-bit.json'))
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
def mask(X):return sum(1<<j for j in X)
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def basisR(V):
 B={}
 for i,x in enumerate(V):
  t=1<<i
  while x:
   k=x.bit_length()-1
   if k not in B:B[k]=(x,t);break
   y,v=B[k];x^=y;t^=v
 return B
def red(x,B):
 y=0
 for k,(v,t) in sorted(B.items(),reverse=True):
  if x>>k&1:x^=v;y^=t
 return x,y
def exact_mask(V):return mask(i for i,x in enumerate(V)if x%2)
out=[]
for case in F:
 b=case['block'];a=case['free_axis'];k,l=[i for i in range(3)if i!=a];s,t,z=['uvw'[i]for i in [k,l,a]]
 d,e=case['projected_pair_dims'];T={i:(mask(u),mask(v))for i,u,v in case['reduced_anchor_pair_factors']}
 W=json.load(open(f'FMM-A715-two-helper-rectangle-block{b}-axis{a}.json'));assert not W['timed_out']
 G=collections.defaultdict(list)
 for q in W['real']:G[tuple(q['helpers'])].append(q)
 def pair(u,v):return sum(v<<(i*e)for i in bits(u))
 recs=[]
 for h,qs in G.items():
  A,B=[[exact_mask(O[k][i])for i in h]for k in (s,t)]
  Pc=[basisR(V)for V in [A,B]]
  P1=[pair(u,v)for u,v in itertools.product(A,B)];B0=basisR(P1);assert len(B0)==4
  poly=[]
  for q in qs:
   L=int(q['raw_dyad_hex'],16);missing,c=red(L,B0)
   poly.append((q['mixed_grade_mask'],list(q['frozen_anchor_support']),missing,c))
  if any(t[2]for t in poly):
   recs.append(dict(helpers=h,pure=False,contacts=[dict(mixed_grade_mask=s0,support=H,mixed_native_hex=hex(r),helper_coord=c)for s0,H,r,c in poly]))
   continue
  B1=basisR([q[3]for q in poly])
  # Plot rank-one endpoint cosets against all external coefficient slices over F2.
  C=[red((O[z][h[0]][j]&1)^(8*(O[z][h[1]][j]&1)),B1)[0]for j in range(len(O[z][0]))]
  S=set(C)-{0};good=[]
  for u,v in itertools.product(range(1,4),repeat=2):
   p0=mask(i*2+j for i,j in itertools.product(bits(u),bits(v)))
   r,co=red(p0,B1)
   if S<={r}:good.append([u,v])
  recs.append(dict(helpers=h,pure=True,external_coset_rank=len(basisR(C)),rankone_remainders=good,contact_dim=len(B1),grade_basis=[c for _,_,_,c in poly]))
  if good:
   print('POTENTIAL 312',b,a,h,good,flush=True)
 V=[S for S in recs if not S['pure']]
 R=[v for v in recs if v['pure']and v['rankone_remainders']]
 print(b,a,'certified helper pairs with contact',len(G),'native coupling',len(V),'pure rank1 remainder',len(R),'coupled IDs',[x['helpers']for x in V],flush=True)
 out.append(dict(block=b,axis=a,records=recs,coupled=len(V),potential_pure=len(R)))
with open('FMM-A717-two-helper-native-contact-shadow.json','x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
