"""Parity of rank-tight colored projectors couples the four physical blocks through one kernel."""
import json
from fmm_a481_macro_one_block_flag_projection import makemacro
from fmm_a478_coupled_macro_substitution_closure import rank
from collections import Counter

D=json.load(open('FMM-A648-native-eight-exact-modal-slice-pressure.json'))
E=json.load(open('FMM-A651-native-eight-tight-shared-slice-intersections.json'))
F=json.load(open('FMM-A652-native-eight-tight-shared-hall-and-audit.json'))
S=json.load(open('FMM-A467-local-mm-core-physical-gauge-orbits.json'))['cores'][3]['canonical_slots']
def add(B,x,y):
 while x:
  k=x.bit_length()-1
  if k not in B:B[k]=x,y;return 0
  z,w=B[k];x^=z;y^=w
 return y
def solve(B,u):
 x=0
 while u:
  q=u.bit_length()-1
  assert q in B
  z,c=B[q];u^=z;x^=c
 return x
def atom(u,h,w,d,e):
 z=sum(u<<(d*j)for j in range(e)if w>>j&1);return sum(z<<(d*e*q)for q in range(3)if h>>q&1)
O=[]
for X,Q in zip(E,F):
 assert X['case']==Q['case']
 if Q['closure_span']or Q['hall_violations']:continue
 i=X['case'];I=X['rep'];q0=X['q_basis'];d,Z,_=makemacro(S,I);T=list(zip(*Z))
 M=[0]+[sum([0])for _ in range(7)]
 for q in range(1,8):
  l=0
  for k in range(3):
   if q>>k&1:l^=q0[k]
  M[q]=l
 P=[];B={};K=[]
 for h,(U,W) in X['colors'].items():
  h=int(h)
  for u in U:
   for w in W:
    v=1<<len(P);P.append((u,h,w))
    z=add(B,atom(u,h,w,d[0],d[2]),v)
    if z:K.append(z)
 assert len(P)==len(B)+len(K) and rank(K)==len(K)
 Eqs=[]
 for q in range(1,8):
  G={}
  for k in range(d[2]):
   z=0
   for u,v,w in T:
    if w>>k&1 and (v&M[q]).bit_count()%2:z^=u
   add(G,z,1<<k)
  for h in range(1,8):
   if not (h&q).bit_count()%2:continue
   v=sum(1<<j for j,(u,g,w)in enumerate(P)if g==h and (w&solve(G,u)).bit_count()%2)
   eq=sum(1<<k for k,z in enumerate(K)if (z&v).bit_count()%2)
   Eqs.append((eq,Q['forced_counts'][str(h)]%2,q,h))
 R={};cert=None
 for k,(eq,v,q,h)in enumerate(Eqs):
  z=add(R,eq,(v<<32)|(1<<k))
  if z>>32:
   ids=[j for j in range(len(Eqs))if z>>j&1];assert len(ids)>0
   assert not __import__('functools').reduce(int.__xor__,(Eqs[j][0]for j in ids),0)
   assert sum(Eqs[j][1]for j in ids)%2==1
   cert=[(Eqs[j][2],Eqs[j][3])for j in ids]
   break
 print(i,X['mult'],len(K),len(R),'closed',bool(cert),cert,flush=True)
 O.append(dict(case=i,mult=X['mult'],kernel_basis=K,closed=bool(cert),inconsistent_trace_constraints=cert))
with open('FMM-A654-native-eight-tight-shared-trace-parity.json','x')as f:json.dump(O,f,indent=2);f.write('\n')
