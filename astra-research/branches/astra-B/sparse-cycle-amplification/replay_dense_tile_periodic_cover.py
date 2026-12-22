#!/usr/bin/env python3
"""Finite exact tests for binary selectors, periodic covers, and ordered tape.
No sampling validation of the asymptotic thin theorem or discrepancy bound.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import product
import random, json
from pathlib import Path
rng=random.Random(3814102)
S=Counter()
MOD=15

def mm(A,B):
 return tuple((A[2*i]*B[j]+A[2*i+1]*B[2+j])%MOD for i in range(2) for j in range(2))
def sm(xs):
 z=[0]*4
 for a in xs:
  for i in range(4):z[i]=(z[i]+a[i])%MOD
 return tuple(z)
def sc(c,a):return tuple(c*v%MOD for v in a)
def mat():return tuple(rng.randrange(MOD) for _ in range(4))
def perm(D):return tuple(rng.sample(range(D),D))
def parity(x):return x.bit_count()&1

def choose_C(L,d):
 k=2**d; weights=[0]*k; columns=[]
 prev=Fraction(k-1)
 for i in range(L):
  z=min(range(k),key=lambda col:sum(Fraction(1,1<<(weights[x]+parity(x&col))) for x in range(1,k)))
  columns.append(z)
  for x in range(k):weights[x]+=parity(x&z)
  curr=sum(Fraction(1,1<<weights[x]) for x in range(1,k))
  assert curr<=prev*Fraction(3,4); prev=curr
 C=[sum(parity(x&c)<<i for i,c in enumerate(columns)) for x in range(k)]
 assert sum(Fraction(1,1<<x.bit_count()) for x in C[1:])==prev
 assert prev<=(k-1)*Fraction(3,4)**L
 S['enumerator_columns']+=L
 return C,prev

def fmul(a,b,h):
 result=0
 while b:
  if b&1:result^=a
  b>>=1; a<<=1
  if a>>h:a^={1:3,2:7}[h]
 return result

def tile_setup(L,d,w,D):
 C,psi=choose_C(L,d);B=2**L; k=2**d; h=d//2
 assert len(set(C))==k and w-1<=2**h
 eligible={s for s in range(B) if any(s&cols==0 for cols in C[1:])}
 assert len(eligible)<=B*psi
 groups=[];bad=[];covered=set()
 for t in range(B):
  H=[t&c for c in C]
  if len(set(H))<k:
   bad.extend((x,x^t) for x in range(B));continue
  for x in range(B):
   if x!=min(x^p for p in H):continue
   left=[x^p for p in H];right=[l^t for l in left]
   assert len(set(left))==len(set(right))==k
   for pair in zip(left,right):assert pair not in covered;covered.add(pair)
   for i,j in product(range(k),repeat=2):
    if i!=j:
     assert left[i]^right[j] == t&(B-1-C[i^j]);assert left[i]^right[j] in eligible
     S['selector_cross_identities']+=1
   groups.append((left,right))
 assert len(bad)//B<=B*psi
 assert len(covered)+len(bad)==B*B
 assert len(groups) and bad
 classes=[defaultdict(list) for _ in range(w-1)]
 for l in range(w-1):
  for z in range(k):classes[l][(z&(2**h-1))^fmul(l,z>>h,h)].append(z)
 in_group=[{} for _ in range(w-1)]
 for l in range(w-1):
  for g in classes[l].values():
   for i in g: in_group[l][i]=tuple(g)
 assert all(sum(j in in_group[l][i] for l in range(w-1))<=1 for i,j in product(range(k),repeat=2) if i!=j)
 # Compile purely symbolic per-output ordered occurrence maps once.
 routes=[]
 for i in range(k):
  PA=[(i,w-1,1)];PB=[(i,w-1,-1)];co=Counter()
  for l in range(w-1):
   g=in_group[l][i]
   for j in g:
    if j!=i:PA.append((j,l,1));PB.append((j,l,1))
   for a,b in product(g,repeat=2):co[a,b,l,l]+=1
  for a,l,c in PA:
   for b,r,g in PB:co[a,b,l,r]-=c*g
  diag={key:v for key,v in co.items() if key[0]==key[1] and v}
  assert diag=={(i,i,l,l):1 for l in range(w)}
  crosses={key:-v for key,v in co.items() if key[0]!=key[1] and v}
  routes.append((PA,PB,crosses))
 return eligible,groups,bad,classes,in_group,routes

def fixture(L,d,w,D,b):
 B=2**L;Q=2*B;G=2**b;special=(1,1)
 eligible,groups,bad,classes,in_group,routes=tile_setup(L,d,w,D)
 lookup={(a,x):perm(D) for a,x in product(range(Q),repeat=2)}
 # Force a tag cycle in a distinct 4-cycle wholly inside macro (0,0).
 forced=[(0,0),(1,0),(1,1),(0,1)]
 target=list(rng.sample(range(D),D));cyc={a:t for a,t in zip(target,target[1:]+target[:1])}
 last=[-1]*D
 for i in range(D):
  v=i
  for step,key in enumerate(forced[:3]):
   p=lookup[key];v=p[v] if step!=1 else p.index(v)
  last[cyc[i]]=v
 lookup[forced[3]]=tuple(last)
 tau=lambda a,x,g:(g+int((a//B,x//B)==special))%G
 edges=set(); graph=defaultdict(list)
 for a,x,i,g in product(range(Q),range(Q),range(D),range(G)):
  left=(0,a,i,g);right=(1,x,lookup[a,x][i],tau(a,x,g))
  assert (left,right) not in edges;edges.add((left,right));graph[left].append(right);graph[right].append(left)
 root=(0,0,0,0);visited={root};q=deque(visited)
 while q:
  for v in graph[q.popleft()]:
   if v not in visited:q.append(v);visited.add(v)
 assert len(visited)==2*Q*D*G and all(len(graph[v])==Q for v in visited)
 S['bfs_vertices']+=len(visited)
 inputs={v:tuple(mat() for _ in range(w)) for v in visited}
 actual=set()
 for a0,x0,g in product(range(0,Q,B),range(0,Q,B),range(G)):
  η=tau(a0,x0,g)
  if η==0 and g==G-1:S['sheet_wrap_tiles']+=1
  aa=lambda x,i:inputs[0,a0+x,i,g]
  bb=lambda y,j:inputs[1,x0+y,j,η]
  sig=lambda x,y,i:lookup[a0+x,x0+y][i]
  bank={(x,y,i,j,l,r):mm(aa(x,i)[l],bb(y,j)[r]) for x,y,i,j,l,r in
         product(range(B),range(B),range(D),range(D),range(w),range(w)) if x^y in eligible}
  assert len(bank)==B*len(eligible)*D*D*w*w
  S['charged_bank_keys']+=len(bank)
  def claim(x,y,i,output):
   j=sig(x,y,i);key=(0,a0+x,i,g),(1,x0+y,j,η)
   assert key in edges and key not in actual;actual.add(key)
   assert output==sm(mm(a,b) for a,b in zip(aa(x,i),bb(y,j)))
  for (x,y),tag in product(bad,range(D)):
   claim(x,y,tag,sm(mm(a,b) for a,b in zip(aa(x,tag),bb(y,sig(x,y,tag)))))
   S['bad_type_naive_outputs']+=1
  for (left,right),tag in product(groups,range(D)):
   A=[aa(x,tag) for x in left]; J=[sig(x,y,tag) for x,y in zip(left,right)];Bv=[bb(y,j) for y,j in zip(right,J)]
   shared={}
   for l,cls in enumerate(classes):
    for pts in cls.values():
     g0=tuple(pts);shared[l,g0]=mm(sm(A[n][l] for n in pts),sm(Bv[n][l] for n in pts))
   S['shared_products']+=len(shared)
   for k,(pa,pb,co) in enumerate(routes):
    val=[shared[l,in_group[l][k]] for l in range(w-1)]
    val.append(sc(-1,mm(sm(sc(v,A[a][l]) for a,l,v in pa),sm(sc(v,Bv[a][l]) for a,l,v in pb))))
    wrong=val.copy(); wrongtag=val.copy()
    for (a,e,l,r),c in co.items():
     x,y=left[a],right[e];j=J[e]
     val.append(sc(c,bank[x,y,tag,j,l,r]));wrong.append(sc(c,mm(Bv[e][r],A[a][l])))
     wrongj=sig(x,y,tag);wrongtag.append(sc(c,bank[x,y,tag,wrongj,l,r]))
     S['tag_mismatch_crosses']+=j!=wrongj
     S['bank_reads']+=1
    exact=sm(val);claim(left[k],right[k],tag,exact)
    S['wrong_order_mutants']+=exact!=sm(wrong);S['wrong_tag_mutants']+=exact!=sm(wrongtag)
    S['signed_outputs']+=1
 assert actual==edges
 S['owned_outputs']+=len(actual)

fixture(4,2,3,3,2)
fixture(5,4,5,3,2)
assert S['wrong_order_mutants'] and S['wrong_tag_mutants'] and S['sheet_wrap_tiles']
# Rational margin checks with strict elementary c0>0.415, established by (4/3)^200>2^83.
assert 4**200>3**200*2**83
bank=Fraction(83,200)-Fraction(5,100)-Fraction(8,100)-Fraction(9,100)
loss=Fraction(205,100)**2/22
shared=Fraction(45,1000)-Fraction(4,100)
sharedloss=Fraction(9,100)**2/22
assert bank>loss and shared>sharedloss
out={**S, 'proven_lower_bank_margin':str(bank-loss),'exact_shared_gap':str(shared-sharedloss)}
p=Path(__file__).with_name('DENSE-TILE-PERIODIC-COVER-OUTPUT-OPTIMAL-REPLAY.json')
p.write_text(json.dumps(out,indent=2)+'\n');print(out)
