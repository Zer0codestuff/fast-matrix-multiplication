"""Use tight shared-slice pressure, retaining the per-color matrix factor intersections."""
from collections import Counter
import json
from fmm_a481_macro_one_block_flag_projection import makemacro
from fmm_a478_coupled_macro_substitution_closure import rank

D=json.load(open('FMM-A648-native-eight-exact-modal-slice-pressure.json'))
S=json.load(open('FMM-A467-local-mm-core-physical-gauge-orbits.json'))['cores'][3]['canonical_slots']
def add(B,x):
 while x:
  i=x.bit_length()-1
  if i not in B:B[i]=x;return
  x^=B[i]
def basis(L):
 B={}
 for v in L:add(B,v)
 return list(B.values())
def sub(X):
 G={0}
 for x in X:G|={x^y for y in G}
 return G
def rem(B,v):
 for i in sorted(B,reverse=True):
  if v>>i&1:v^=B[i]
 return v
def pair(a,b,d):
 return sum(a<<(d*i)for i in range(b.bit_length())if b>>i&1)
def tri(a,b,c,da,db):
 return sum(pair(a,c,da)<<(da*db*i)for i in range(b.bit_length())if b>>i&1)

O=[]
for i,X in enumerate(D):
 J=X['results'][1]
 if J['optimum']!='31/4':continue
 d,Z,_=makemacro(S,X['rep']);M=list(zip(*Z))
 Q=sorted(map(int,J['dual']));K=basis(Q);assert len(K)==3 and sub(K)-{0}==set(Q)
 A={};sumrank=0
 for h in range(1,8):
  U=set(range(1<<d[0]));W=set(range(1<<d[2]))
  for a in range(1,8):
   if not (a&h).bit_count()%2:continue
   q=0
   for j,z in enumerate(K):
    if a>>j&1:q^=z
   r0=[0]*d[0];r2=[0]*d[2]
   for u,v,w in M:
    if not (v&q).bit_count()%2:continue
    for j in range(d[0]):
     if u>>j&1:r0[j]^=w
    for j in range(d[2]):
     if w>>j&1:r2[j]^=u
   U&=sub(r2);W&=sub(r0)
  A[h]=(basis(U),basis(W))
  sumrank+=len(A[h][0])*len(A[h][1])
 C={}
 for h,(U,W) in A.items():
  for u in U:
   for w in W:add(C,tri(u,h,w,d[0],d[2]))
 z=0
 for u,v,w in M:
  h=sum(((v&q).bit_count()%2)<<j for j,q in enumerate(K))
  z^=tri(u,h,w,d[0],d[2])
 delta=rem(C,z)
 # Offdiagonal colored matrices are forced to be zero by injectivity; each diagonal local block costs ceil(31/4)=8.
 good=bool(delta) or len(C)==sumrank
 print(i,X['rep'],len(X['members']),sumrank,len(C),delta.bit_length(),good,flush=True)
 O.append(dict(case=i,rep=X['rep'],mult=len(X['members']), colors=A, color_sumdim=sumrank, colored_span=len(C), target_miss=bool(delta), closed=good, q_basis=K))
print('SUMMARY',len(O),sum(x['closed']for x in O),sum(x['mult']for x in O if x['closed']))
with open('FMM-A651-native-eight-tight-shared-slice-intersections.json','x')as f:json.dump(O,f,indent=2);f.write('\n')
