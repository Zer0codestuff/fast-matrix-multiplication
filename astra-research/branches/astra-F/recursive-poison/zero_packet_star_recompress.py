#!/usr/bin/env python3
"""Try to shrink Fano zero packets, allowing detecting duals to change."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import permutations
from functools import lru_cache
import random,json,sys
P=Path(__file__).parent
def bits(x):
 while x:
  t=x&-x;yield t.bit_length()-1;x^=t
def xor(L):
 x=0
 for a in L:x^=a
 return x
def span(B):
 A=[0]
 for x in B:A += [u^x for u in A]
 return A
def mat(a,b,n):return sum(b<<(n*i) for i in bits(a))
def u_basis(W):
 L=[0];B=[]
 for x in W:
  if x not in L:B.append(x);L += [y^x for y in L]
 return B
def syms(B):
 Z=span(B);r=len(B)
 def go(a,lin):
  if len(a)==r:yield a;return
  for x in Z:
   if x not in lin:yield from go(a+[x],lin+[y^x for y in lin])
 yield from go([],[0])
def sample_bases(B,k):
 Z=span(B);r=len(B)
 for _ in range(k):
  A=[];L=[0]
  for i in range(r):
   next_x=rng.choice([x for x in Z if x not in L])
   A.append(next_x);L += [y^next_x for y in L]
  yield A
def compass(T,n):
 m=xor(mat(x,y,n) for x,y in T)
 col=[sum(((m>>(i*n+j))&1)<<i for i in range(max(x.bit_length() for x,y in T))) for j in range(n)]
 B=u_basis(col); R=len(B)
 if R==len(T):return [tuple(T)]
 out=[]
 bases=syms(B) if R<=3 else sample_bases(B,8)
 for U in bases:
  iso={x:i for i,x in enumerate(span(U))}
  V=[sum(((iso[x]>>i)&1)<<j for j,x in enumerate(col)) for i in range(R)]
  H=tuple(sorted(zip(U,V)))
  assert xor(mat(x,y,n) for x,y in H)==m
  out.append(H)
 return [tuple(T)]+sorted(set(out))
def proof(shape):
 da,db,dc=shape
 @lru_cache(8192)
 def coeff(t):
  return sum(t[2]<<(dc*(db*i+j)) for i in bits(t[0]) for j in bits(t[1]))
 @lru_cache(8192)
 def cols(t):
  return tuple(coeff(t[:i]+(1<<j,)+t[i+1:]) for i in range(3) for j in range(shape[i]))
 def cert(T):
  odd=h=0; row=[0]*(da*db*dc)
  for t in T:
   v=coeff(t);h^=odd&v;odd^=v
  assert odd==0
  for t in T:
   for v in cols(t):
    while v:
     i=v.bit_length()-1
     if row[i]:v^=row[i]
     else:row[i]=v;break
  while h:
   i=h.bit_length()-1
   if not row[i]:break
   h^=row[i]
  return h!=0
 return cert
rng=random.Random(6207)
def run(T,d,style,tries):
 cert=proof(d)
 assert cert(T)
 for K in range(3):
  axes=[i for i in range(3) if i!=K]
  F=defaultdict(list)
  for t in T:F[t[K]].append(tuple(t[i] for i in axes))
  charts=[]
  for a,pairs in F.items():
   H=compass(pairs,d[axes[1]])
   terms=[]
   for V in H:
    z=[]
    for b,c in V:
     t=[0]*3
     for i,v in zip([K,*axes],(a,b,c)):t[i]=v
     z.append(tuple(t))
    terms.append(z)
   charts.append(terms)
  if all(len(x)==1 for x in charts):continue
  print('family',style,K,'sizes',[len(w) for w in charts],flush=True)
  def mixed(choice):
   T0=[t for x,c in zip(charts,choice) for t in x[c]]
   T0=sorted(t for t,n in Counter(T0).items() if n%2)
   if len(T0)>=len(T):return False
   if not cert(T0):return False
   msg=dict(shape=d,original_len=len(T),length=len(T0),terms=T0,original=style,axis=K,choice=choice)
   print('obstruction',json.dumps(msg),flush=True)
   (P/'zero_packet_smaller_star_obstruction.json').write_text(json.dumps(msg,indent=2)+'\n')
   return True
  for i,V in enumerate(charts):
   for j in range(1,len(V)):
    C=[0]*len(charts);C[i]=j
    if mixed(C):return True
  for _ in range(tries):
   p=rng.choice((0.2,0.4,0.7,1))
   C=[rng.randrange(len(V)) if rng.random()<p else 0 for V in charts]
   if mixed(C):return True
 return False
if __name__=="__main__":
 A=json.loads((P/'dual_fano_short_packet_result.json').read_text())
 D=json.loads((P/'fano_zero_packet_certificate_result.json').read_text())
 T=[(A['terms'],A['shape'],'dual Fano 28'), (D['Fano_terms'],D['Fano']['shape'],'Fano 28')]
 for f in P.glob('zero_packet_cp7_width6_relation*.json'):
  V=json.loads(f.read_text());T.append((V['terms'],[7,len(V['B']),len(V['C'])],f.stem))
 for t,d,s in T:
  if run(list(map(tuple,t)),d,s,int(sys.argv[1]) if len(sys.argv)>1 else 1000):break
