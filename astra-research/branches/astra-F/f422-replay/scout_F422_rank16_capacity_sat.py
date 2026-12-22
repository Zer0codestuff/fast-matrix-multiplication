"""Finite-field tensor-rank necessary conditions only. Legal placements are NOT decompositions."""
from pathlib import Path
import itertools, json, os, sys, time
from collections import Counter
root=Path(__file__).resolve().parent
br=root.parent
sys.path.insert(0,str(br/'sat-local/vendor'))
from pysat.solvers import Cadical195
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
P=IDPool()
slots={x: [P.id((x,j))for j in (1,2)]for x in range(1,256)}
inputs=[u for l in slots.values()for u in l]
D=json.loads((br/'f421-replay/residual16_binary_exact_projection.json').read_text())['projected_tensor_row_bits']

def r(A):
 R={}
 for v in A:
  while v:
   k=v.bit_length()-1
   if k in R:v^=R[k]
   else:R[k]=v;break
 return len(R)

def mask(X):return sum(1<<x for x in X)
def normspace(b):return mask(x for x in range(1,256) if not any((g&x).bit_count()%2 for g in b))
def xors(M):
 x=0
 for v in M:x^=v
 return x
def words(Q):
 while Q:
  z=Q&-Q;Q^=z;yield z.bit_length()-1
U={}
for d in (3,5):
 for s in (root/f'cap_axis0_d{d}.txt').read_text().splitlines():
  cap,*b=map(int,s.split())
  h=normspace(b);assert h not in U
  U[h]=cap
for u in range(1,256):
 rr=r([xors(D[i][j]for i in range(8)if u>>i&1)for j in range(8)])
 U[normspace([u])]=16-rr
assert len(U)==2*97155+255
# At most two copies of each label: every nonzero label occurs in a capacity-two flag.
twocover=0
for h,c in U.items():
 if c==2:twocover|=h
assert twocover==((1<<256)-2)

use=300
count=0
clauses=[]
def add_card(f,h,c):
 global count
 count+=1
 n=[v for x in words(h) for v in slots[x]]
 q=CardEnc.atmost(n,c,vpool=P,encoding=EncType.seqcounter).clauses
 f.append_formula(q)
 clauses.extend(q)

orig=CardEnc.equals(inputs,16,vpool=P,encoding=EncType.seqcounter).clauses
orig.extend([-b,a]for a,b in slots.values())
clauses.extend(orig)
now=time.monotonic()
last={}
with Cadical195(bootstrap_with=orig,with_proof=False) as f:
 added=set()
 for h,c in U.items():
  if h.bit_count()==127:
   add_card(f,h,c);added.add(h)
 hint=(root/'scout16conf.log').read_text().splitlines()
 hint2=(root/'scout16.log').read_text().splitlines()
 H=[list(map(int,l.split('labels')[1].split()))for l in hint+hint2 if 'labels' in l]
 H.sort(key=lambda t:sum(max(0,sum(bool(h>>x&1)for x in t)-c)**2 for h,c in U.items()))
 if H:
  C=Counter(H[0]);f.set_phases([v if C[x]>i else -v for x,L in slots.items()for i,v in enumerate(L)])
 for j in range(use):
  f.conf_budget(30000)
  ok=f.solve_limited()
  if not ok:
   print(j,'result',ok,'vars',P.top,'active capacities',len(added),'secs',time.monotonic()-now,flush=True)
   if ok is False:
    last=dict(status='candidate UNSAT to replay with proof',nc=len(clauses),vars=P.top,count=count)
    (root/'capacity16_active.cnf').write_text(f'p cnf {P.top} {len(clauses)}\n'+'\n'.join(' '.join(map(str,row+[0]))for row in clauses)+'\n')
    break
   if time.monotonic()-now>100:break
   continue
  S=set(v for v in f.get_model()if v>0)
  V=[[x for x in slots if slots[x][i] in S]for i in range(2)]
  W=list(map(mask,V))
  assert len(V[0])+len(V[1])==16 and set(V[1])<=set(V[0])
  B=[(h,c,(h&W[0]).bit_count()+(h&W[1]).bit_count())for h,c in U.items()]
  B=[(h,c,v)for h,c,v in B if v>c]
  if j%5==0 or not B:print(j,'failed',len(B),'score',sum((v-c)**2for h,c,v in B),'active',count,'secs',round(time.monotonic()-now,2),flush=True)
  if not B:
   last=dict(status='feasible capacity relaxation',labels=V[0]+V[1],rank=r(V[0]),checks=len(U))
   break
  # Add all violated inequalities for accepted models, preserving global validity.
  for h,c,v in B:
   assert h not in added
   add_card(f,h,c);added.add(h)
  if time.monotonic()-now>180:break
print(last,flush=True)
(root/'scout_rank16_capacity_result.json').write_text(json.dumps(last,indent=2)+'\n')
