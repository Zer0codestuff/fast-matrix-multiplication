"""Intersect all adaptive retraction envelopes, not just fixed matrices."""
import json,itertools,collections,sys
suffix=sys.argv[1] if len(sys.argv)>1 else ''; F=json.load(open(f'FMM-A716-one-anchor-cover-independent{suffix}.json'));G=json.load(open('FMM-A693-dyad-one-wing-independent-bit.json'))
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));T=json.load(open('FMM-A720-dependency-prerequisite-for-unrestricted-thaw.json'))
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def xsum(G):
 x=0
 for u in G:x^=u
 return x
def basis(V):
 B={}
 for v in V:
  while v:
   i=v.bit_length()-1
   if i not in B:B[i]=v;break
   v^=B[i]
 return B
def rem(v,B):
 for i,x in sorted(B.items(),reverse=True):
  if v>>i&1:v^=x
 return v
def ker(V):
 B={};K=[]
 for j,w in enumerate(V):
  t=1<<j
  while w:
   k=w.bit_length()-1
   if k not in B:B[k]=(w,t);break
   z,c=B[k];w^=z;t^=c
  if not w:K.append(t)
 return K
def ortho(B,d):
 M=sorted(B.values())
 return basis(ker(mask(i for i,v in enumerate(M)if v>>j&1)for j in range(d)))
L=[]
for C in F:
 b=C['block'];a=C['axis'];u,v=['uvw'[i]for i in range(3)if i!=a];G0=next(q for q in G if [q['block'],q['free_axis']]==[b,a]);D=G0['projected_pair_dims']
 E={i:(mask(x),mask(y))for i,x,y in G0['reduced_anchor_pair_factors']};I=sorted(E)
 C0=next(q for q in T if [q['block'],q['axis']]==[b,a])
 if not C['retractions']:continue
 side=[];J=[]
 for k in range(2):
  M=[]
  for R in C['retractions']:
   must=set(I)-set(R['neutralized'][1-k]);B=basis(E[j][k]for j in must)
   # Every actual kept raw factor lies in a fixed binary retraction kernel on this side.
   raw=basis(bt(O[[u,v][k]][j])for j in must);assert len(raw)==len(B)
   M.append((must,B,ortho(B,D[k])))
  B0=basis(v for must,B,W in M for v in W.values())
  V=ortho(B0,D[k]);J.append(V)
  assert all(not rem(v,B)for _,B,_ in M for v in V.values())
  side.append(dict(safe_projected_span=[str(v)for v in V.values()],compatible_projected_dim=len(V),individual_envelope_dims=[len(B)for _,B,_ in M]))
 d,e=D
 def pair(x,y):return sum(y<<(k*e)for k in bits(x))
 B0=[]
 for i in I:
  x,y=E[i];A=bt(O[u][i]);B=bt(O[v][i]);r=rem(x,J[0]);s=rem(y,J[1]);B0.append(pair(r,B)^(pair(A,s)<<(d*e)))
 KK=ker(B0);ALL=0
 for h in KK:ALL|=h
 idx={j:i for i,j in enumerate(I)}
 # For any observer A(M): both required helper coordinates must be one.
 # Two nonzero restriction functionals on a linear F2 space are jointly satisfiable.
 rare=[h for h in C0['dependent_pairs']if all(ALL>>idx[i]&1 for i in h)]
 print(b,a,'safe projected dimensions',list(map(len,J)),'safe pair anchor span',len(KK),'possible helper pairs',len(rare),'of',len(C0['dependent_pairs']),flush=True)
 L.append(dict(block=b,axis=a,adaptive_envelopes=side,within_physical_safe_pair_span=[[I[j]for j in bits(x)]for x in KK],remaining_dependent_helpers=rare))
with open(f'FMM-A723-adaptive-separator-safe-envelope{suffix}.json','x')as file:json.dump(L,file,separators=(',',':'));file.write('\n')
