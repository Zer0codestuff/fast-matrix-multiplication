#!/usr/bin/env python3
"""Sample duals in exact Fano-tape annihilators; look for shorter carry certificates."""
from pathlib import Path
import json,random,sys
from itertools import product
from zero_packet_cp7_full_bank import solve
from zero_packet_star_recompress import bits,xor
P=Path(__file__).parent
A=json.loads((P/'dual_fano_short_packet_result.json').read_text())
D=json.loads((P/'fano_zero_packet_certificate_result.json').read_text())
src=[(A['terms'],A['shape'],'dual Fano 28'), (D['Fano_terms'],D['Fano']['shape'],'Fano 28')]
for f in P.glob('zero_packet_cp7_width6_relation*.json'):
 V=json.loads(f.read_text());src.append((V['terms'],[7,len(V['B']),len(V['C'])],f.stem))

def cert_space(T,d):
 a,b,c=d; N=a*b*c
 def v(t):
  x,y,z=t
  return sum(z<<(c*(b*i+j)) for i in bits(x) for j in bits(y))
 J={}
 for t in T:
  for i,q in enumerate(d):
   for j in range(q):
    f=v(t[:i]+(1<<j,)+t[i+1:])
    while f:
     p=f.bit_length()-1
     if p not in J:J[p]=f;break
     f^=J[p]
 H=[]
 for p in range(N):
  if p in J:continue
  t=1<<p
  for k in sorted(J):
   if (t&J[k]).bit_count()%2:t|=1<<k
  H.append(t)
 h=o=0
 for t in T:
  f=v(t);h^=o&f;o^=f
 assert not o
 m=sum(((h&t).bit_count()%2)<<j for j,t in enumerate(H))
 assert m
 return H,m

def atoms(phi,d):
 a,b,c=d
 M=[[phi>>(c*(i*b+j))&((1<<c)-1) for j in range(b)] for i in range(a)]
 X=[]
 for x in range(1,1<<a):
  L=[xor(M[i][j] for i in bits(x)) for j in range(b)]
  X.append((x,L,sum(1<<z for z in range(1,1<<c) if all((t&z).bit_count()%2==0 for t in L))))
 Y=[]
 for y in range(1,1<<b):
  L=[xor(M[i][j] for j in bits(y)) for i in range(a)]
  Y.append((y,sum(1<<z for z in range(1,1<<c) if all((t&z).bit_count()%2==0 for t in L))))
 for x,L,S in X:
  for y,T in Y:
   if not S&T or xor(L[j] for j in bits(y)):continue
   xy=sum(1<<(c*(i*b+j)) for i in bits(x) for j in bits(y))
   for z in bits(S&T):
    v=sum(z<<i for i in bits(xy))
    h=(v&phi).bit_count();assert not h%2
    yield v,(h//2)%2,(x,y,z)

rng=random.Random(92127)
maxn=int(sys.argv[1]) if len(sys.argv)>1 else 160
for t,d,tag in src:
 t=list(map(tuple,t))
 H,m=cert_space(t,d)
 subsets=range(1,1<<len(H)) if len(H)<=8 else (rng.randrange(1,1<<len(H)) for _ in range(maxn))
 max_a=tries=0;min_a=1<<20
 for s in subsets:
  if (s&m).bit_count()%2==0:continue
  phi=xor(H[j] for j in bits(s));L=list(atoms(phi,d))
  tries+=1; max_a=max(max_a,len(L));min_a=min(min_a,len(L))
  q=solve(L)
  assert q is not None
  if len(q)>=28:q=solve(L,rng,32) or q
  if len(q)<28:
   V=dict(shape=d,source=tag,length=len(q),terms=q,phi=phi,legal=len(L))
   print('obstruction',json.dumps(V),flush=True)
   (P/'zero_packet_smaller_dual_obstruction.json').write_text(json.dumps(V,indent=2)+'\n')
   sys.exit()
 print(tag,'dual_space',len(H),'tested',tries,'legal-range',min_a,max_a,flush=True)
