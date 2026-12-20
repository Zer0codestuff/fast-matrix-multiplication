"""Generate exact irreducible rank2 grades by grade-preserving additions of catalogue atoms."""
from collections import defaultdict,deque,Counter
from itertools import product
import json,argparse,time
p=argparse.ArgumentParser();p.add_argument('block',type=int);p.add_argument('axis',type=int)
p.add_argument('--max-states',type=int,default=30000);p.add_argument('--max-seconds',type=int,default=40)
a=p.parse_args()
T=next(X for X in json.load(open('FMM-A693-dyad-one-wing-independent-bit.json'))if [X['block'],X['free_axis']]==[a.block,a.axis])
P=json.load(open(f'FMM-A698-heavy-projected-rank1-block{a.block}-axis{a.axis}-min1-seed2.json'));assert P['status']=='unsatisfiable'
Q=json.load(open(f'FMM-A705-irreducible-rank2-block{a.block}-axis{a.axis}-min9-seed2.json'))
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));s,t=['uvw'[i]for i in range(3)if i!=a.axis]
d,e=T['projected_pair_dims'];assert (d,e)==(len(O[s][0]),len(O[t][0]))
def mask(J):return sum(1<<j for j in J)
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def pair(u,v):return sum(v<<(i*e)for i in bits(u))
def xsum(G):
 x=0
 for y in G:x^=y
 return x
def rows(M):
 N=(1<<e)-1
 return [(M>>(i*e))&N for i in range(d)]
def rank(M):
 D={}
 for x in rows(M):
  while x:
   k=x.bit_length()-1
   if k not in D:D[k]=x;break
   x^=D[k]
 return len(D)
def factor(M):
 H=rows(M);u=next((x for x in H if x),0);v=next((x for x in H if x and x!=u),0)
 if not v:return None
 w=u^v
 if any(x not in (0,u,v,w)for x in H):return None
 return [mask(i for i,x in enumerate(H)if x in(u,w)),mask(i for i,x in enumerate(H)if x in(v,w)),u,v]
U,V=defaultdict(list),defaultdict(list);B={};Anch={}
for h,u,v in T['reduced_anchor_pair_factors']:
 A=mask(j for j,w in enumerate(O[s][h])if w%2);b=mask(j for j,w in enumerate(O[t][h])if w%2)
 x,y=mask(u),mask(v)
 Anch[h]=(pair(x,y),pair(A,b),pair(x,b),pair(A,y))
for X in P['verified_solutions']:
 u,v=mask(X['first']),mask(X['second']);h=mask(X['anchors']);m=pair(u,v)
 assert m==xsum(Anch[j][0]for j in bits(h))
 Z=(m,h)
 B[m]=h;U[u].append(Z);V[v].append(Z)
J=deque();seen={};found=[];records=Counter();seed_count=0;start=time.monotonic()
for X in Q['solutions']:
 h=mask(X['anchor_support']);m=xsum(Anch[j][0]for j in bits(h));assert factor(m)
 if m not in seen:seen[m]=h;J.append((m,h));seed_count+=1
while J and len(seen)<a.max_states and time.monotonic()-start<a.max_seconds:
 M,h=J.popleft();x,y,u,v=factor(M)
 nonsplit=all(z not in B for z in [pair(x,u),pair(x,u^v),pair(x^y,u)])
 if nonsplit:
  r,a0,b0=[rank(xsum(Anch[j][k]for j in bits(h)))for k in range(1,4)]
  p,q=r-a0,r-b0;records[(r,p,q)]+=1
  if min(p,q)>=3 and h.bit_count()>=9:
   found.append(dict(anchors=list(bits(h)),raw_rank=r,exterior_ranks=[a0,b0],native_intersections=[p,q],
    factors=[str(z)for z in [x,y,u,v]],grade_hex=hex(M)))
   if len(found)==16:break
 for G in [U[x],U[y],U[x^y],V[u],V[v],V[u^v]]:
  for m,k in G:
   n=M^m
   if n in seen:
    assert seen[n]==(h^k);continue
   if factor(n) is not None:
    seen[n]=h^k;J.append((n,h^k))
assert all(len(Y['anchors'])>=9 and min(Y['native_intersections'])>=3 for Y in found)
print(a.block,a.axis,'seeds',seed_count,'unique visited',len(seen),'queue left',len(J),'irreducible profiles',dict(records),'eligible',len(found),flush=True)
B=dict(block=a.block,free_axis=a.axis,seeds=seed_count,visited=len(seen),queue_left=len(J),irreducible_profiles=[(list(k),v)for k,v in sorted(records.items())],eligible=found,scope='Finite component walk, not a census of all rank-two grades. Eligible grades are not rank312 constructions.')
with open(f'FMM-A709-rank2-grade-atom-component-block{a.block}-axis{a.axis}.json','x')as f:json.dump(B,f,indent=2);f.write('\n')
