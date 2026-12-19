"""Verify the sole remaining unordered native-seven orbit and recover its two wedge seeds."""
import itertools, json
from fmm_a481_macro_one_block_flag_projection import makemacro
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import col
from fmm_a478_coupled_macro_substitution_closure import rank

D=json.load(open('FMM-A480-heterogeneous-macro-exterior-size7.json'))['classes']
T=json.load(open('FMM-A467-local-mm-core-physical-gauge-orbits.json'))['cores'][3]['canonical_slots']
_,A,Q=makemacro(T,D[23]['rep']);_,B,R=makemacro(T,D[24]['rep'])
def basis(pairs,d):
 pivot={}
 for u,v in pairs:
  while u:
   k=u.bit_length()-1
   if k not in pivot:pivot[k]=u,v;break
   U,V=pivot[k];u^=U;v^=V
  else:
   if v:return None
 B=[]
 for i in range(d):
  u=1<<i;v=0
  while u:
   U,V=pivot[u.bit_length()-1];u^=U;v^=V
  B.append(v)
 assert rank(B)==d
 return B
def app(v,L):
 out=0
 for i in range(len(L)):
  if (v>>i)&1:out^=L[i]
 return out
def lift(v,L,n):
 d=len(L)
 return sum(app((v>>(d*i))&((1<<d)-1),L)<<(d*i) for i in range(n))
def expanded(S):
 out=set()
 for a,b,c in S:
  for i in range(a.bit_length()):
   if not a>>i&1:continue
   for j in range(b.bit_length()):
    if not b>>j&1:continue
    for k in range(c.bit_length()):
     if c>>k&1:out.symmetric_difference_update([(i,j,k)])
 return out
F=[]
for g in itertools.permutations(range(7)):
 L=[basis(((a,B[2-j][g[i]]) for i,a in enumerate(A[j])),d) for j,d in enumerate((5,6,4))]
 if None in L:continue
 X=[tuple(lift(x,L[j],3 if j==1 else 4) for j,x in enumerate(q))[::-1] for q in Q]
 assert sorted(X)==sorted(R) and expanded(X)==expanded(R)
 P=[50370,4184,53687,25568,64393]
 P2=[sum(((lift(1<<i,L[2],4)&p).bit_count()%2)<<i for i in range(16)) for p in P]
 F.append(dict(slot_map=g, local_transpose_maps=L, transferred_case24_projection=P2, terms_verified=len(Q), coefficient_support=len(expanded(R))))
assert len(F)==2
with open('FMM-A636-native-seven-transpose-equivalence.json','x') as out:
 json.dump(dict(rep23=D[23]['rep'], rep24=D[24]['rep'], maps=F),out,indent=2);out.write('\n')
print(F)
