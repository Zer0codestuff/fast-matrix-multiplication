"""Recompute the tight shared-slice dictionaries by literal vector checks; add exact counts and Hall tests."""
import itertools,json
from collections import Counter
from fmm_a481_macro_one_block_flag_projection import makemacro
from fmm_a478_coupled_macro_substitution_closure import rank

D=json.load(open('FMM-A648-native-eight-exact-modal-slice-pressure.json'))
E=json.load(open('FMM-A651-native-eight-tight-shared-slice-intersections.json'))
S=json.load(open('FMM-A467-local-mm-core-physical-gauge-orbits.json'))['cores'][3]['canonical_slots']
def add(B,a):
 for x in B:a=min(a,a^x)
 if a:B.append(a);B.sort(reverse=True)
def rem(B,a):
 for x in B:a=min(a,a^x)
 return a
def outer(u,w,d):
 L=0
 while w:
  i=(w&-w).bit_length()-1;L^=u<<(i*d);w^=1<<i
 return L
def prod(u,h,w,d,e):
 z=outer(u,w,d);return sum(z<<(d*e*i)for i in range(3)if h>>i&1)

O=[]
for X in E:
 idx=X['case'];I=X['rep'];q0=X['q_basis'];d,Z,_=makemacro(S,I);T=list(zip(*Z))
 Q=[0]+[(q0[0]if q&1 else 0)^(q0[1]if q&2 else 0)^(q0[2]if q&4 else 0)for q in range(1,8)]
 Sp={}
 for q in range(1,8):
  U=[];W=[]
  for a in range(d[0]):
   t=0
   for u,v,w in T:
    if u>>a&1 and (v&Q[q]).bit_count()%2:t^=w
   add(W,t)
  for b in range(d[2]):
   t=0
   for u,v,w in T:
    if w>>b&1 and (v&Q[q]).bit_count()%2:t^=u
   add(U,t)
  assert len(U)==len(W)
  Sp[q]=(U,W)
 assert sum(len(a)for a,b in Sp.values())==31
 C={h:sum((-1 if not ((h&q).bit_count()%2)else 1)*len(Sp[q][0]) for q in range(1,8))for h in range(1,8)}
 H={};bad=[];G=[];dim=0
 for h in range(1,8):
  Ps=[q for q in range(1,8)if (h&q).bit_count()%2]
  U=[u for u in range(1,1<<d[0])if all(not rem(Sp[q][0],u)for q in Ps)]
  W=[w for w in range(1,1<<d[2])if all(not rem(Sp[q][1],w)for q in Ps)]
  assert [rank(U),rank(W)]==list(map(len,X['colors'][str(h)]))
  dim+=rank(U)*rank(W)
  for u in U:
   for w in W:add(G,prod(u,h,w,d[0],d[2]))
  H[h]=(U,W)
  if C[h]<0:bad.append(('negative',h,C[h]))
 for q in range(1,8):
  Y=[h for h in range(1,8)if (h&q).bit_count()%2]
  for k in range(1,len(Y)+1):
   for J in itertools.combinations(Y,k):
    total=sum(C[h]for h in J)
    for a in (0,1):
     cap=4*rank([x for h in J for x in H[h][a]])
     if cap<total:bad.append(('hall',q,J,a,total,cap))
 TT=0
 for u,v,w in T:
  h=sum(((v&q).bit_count()%2)<<j for j,q in enumerate(q0))
  TT^=prod(u,h,w,d[0],d[2])
 status=bool(rem(G,TT)) or len(G)==dim
 assert dim==X['color_sumdim'] and len(G)==X['colored_span'] and status==X['closed']
 print(idx,X['mult'],status,len(bad), bad[:1],flush=True)
 O.append(dict(case=idx,mult=X['mult'],independent_agreement=True,closure_span=status,forced_counts=C,hall_violations=bad))
with open('FMM-A652-native-eight-tight-shared-hall-and-audit.json','x')as f:json.dump(O,f,indent=2);f.write('\n')
print('counts',sum(x['mult']for x in O if x['closure_span'] or x['hall_violations']))
