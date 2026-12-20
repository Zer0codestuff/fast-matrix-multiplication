"""Use the third-axis free coefficient geometry to close residual two-helper charts."""
import json,itertools,collections
from fractions import Fraction
A=json.load(open('FMM-A506-odd-denominator-four-core-alignment.json'));O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));P=[[[int(Fraction(x))for x in q]for q in row]for row in A['global_lift']]
F=json.load(open('FMM-A718-two-helper-one-sided-substitution.json'));G=json.load(open('FMM-A717-two-helper-native-contact-shadow.json'))
def loc(b):
 U=P[0][6*b:6*b+6]; W=P[2][6*b:6*b+6]
 V=P[1][9*b:9*b+9]if b<3 else [[sum(P[1][9*i+j][k]for i in range(3))for k in range(63)]for j in range(9)]
 return W,V,U
def bas(V):
 B={}
 for v in V:
  while v:
   i=v.bit_length()-1
   if i not in B:B[i]=v;break
   v^=B[i]
 return B
def rem(x,B):
 for i,v in sorted(B.items(),reverse=True):
  if x>>i&1:x^=v
 return x
def bt(V):return sum(1<<j for j,x in enumerate(V)if x%2)
L=[]
for C in F:
 b=C['block'];a=C['axis'];z='uvw'[a];axes=[j for j in range(3)if j!=a]
 N=loc(b);BB=bas(map(bt,N[a]));assert len(BB)==len(N[a])
 R=next(q for q in G if [q['block'],q['axis']]==[b,a])
 H={tuple(x['helpers']):x for x in R['records']}
 W=[];ct=collections.Counter()
 for h in C['open_helpers']:
  x=H[tuple(h)];Z=[bt(O[z][i])for i in h];Q=[rem(z0,BB)for z0 in Z]
  rk=len(bas(Z));rd=len(bas(Q))
  # The A715 contact circuits have at most two generators, individually rank-one
  # prior to any published rank-two linear combination.
  rr=json.load(open(f'FMM-A715-two-helper-rectangle-block{b}-axis{a}.json'))
  P0=[t for t in rr['real']if t['helpers']==h];G0=[p for p in P0 if p['physical_pair_rank']==1]
  assert len(P0)==len(G0)or (len(P0)==3 and len(G0)==2)
  n=len(G0)
  status=None
  if rd==2:status='closed using two free-axis substitutions'
  if rd==1 and rk==2 and n==1:status='closed using one free-axis and one paired-axis substitution'
  if status is None:
   status='open'
   if rd==0 and n==1:status='open only when contact free vector is native'
   if rd==1 and rk==1 and n==1:status='open only when contact free vector is 0 or the common helper vector'
  ct[status]+=1
  W.append(dict(helpers=h,physical_free_rank=rk,exterior_free_rank=rd,raw_rankone_contact_generators=n,status=status))
 print(b,a,dict(ct),'remaining',[r['helpers']for r in W if r['status'].startswith('open')],flush=True)
 L.append(dict(block=b,axis=a,profiles=W))
with open('FMM-A719-two-helper-third-mode-substitution.json','x')as file:json.dump(L,file,separators=(',',':'));file.write('\n')
