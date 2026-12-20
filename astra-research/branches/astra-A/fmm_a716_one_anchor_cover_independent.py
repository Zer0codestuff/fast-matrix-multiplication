"""Recompute the separator family in literal physical coordinates and verify every covered edit."""
from fractions import Fraction
import json,itertools,glob,sys
A=json.load(open('FMM-A506-odd-denominator-four-core-alignment.json'));O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));Q=json.load(open(A['source']))
P=[[[int(Fraction(x))for x in q]for q in row]for row in A['global_lift']]
def loc(b):
 U=P[0][6*b:6*b+6]; W=P[2][6*b:6*b+6]
 V=P[1][9*b:9*b+9]if b<3 else [[sum(P[1][9*i+j][k]for i in range(3))for k in range(63)]for j in range(9)]
 return W,V,U
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def bit(V):return sum(1<<j for j,x in enumerate(V)if x%2)
def linear_retraction(V,X):
 d=len(V[0]);Q={}
 for u,w in [(bit(v),1<<j)for j,v in enumerate(V)]+[(1<<int(i),int(v))for i,v in X.items()]:
  while u:
   k=(u&-u).bit_length()-1
   if k not in Q:Q[k]=(u,w);break
   x,y=Q[k];u^=x;w^=y
  assert u
 assert len(Q)==d
 P={}
 for i,(u,v)in sorted(Q.items(),reverse=True):
  for j,w in P.items():
   if u>>j&1:u^=1<<j;v^=w
  assert u==1<<i
  P[i]=v
 def apply(x):
  v=0
  for j in bits(x):v^=P[j]
  return v
 assert [apply(bit(u))for u in V]==[1<<i for i in range(len(V))]
 return apply,[P[i]for i in range(d)]
out=[]
src=sorted(glob.glob('FMM-A714-one-edited-anchor-cover-block*-axis*.json'))
if len(sys.argv)>1 and sys.argv[1]=='-completed':
 src=[x for x in src if 'block2-axis0' not in x]+sorted(glob.glob('FMM-A731-seeded-one-edited-anchor-cover-block*-axis*.json'))
for file in src:
 F=json.load(open(file));b=F['block'];a=F['axis'];K=[k for k in range(3)if k!=a];Z=loc(b)
 I=[q for q in range(313)if q not in Q['cores'][b]['slots']];Y=set();may=[]
 for x in F['retraction_family']:
  cov=[];M=[]
  for k,C in zip(K,x['native_projection_free_values']):
   f,L=linear_retraction(Z[k],C);M.append(L)
   cov.append([i for i in I if not f(bit(O['uvw'[k]][i]))])
  assert cov==x['neutralized']
  assert set(I)==set(cov[0])|set(cov[1])
  C0={(j,k)for j,k in itertools.product(I,K)if j in cov[K.index(k)]};Y.update(C0);may.append(dict(physical_matrices=M,neutralized=cov))
 assert len(Y)==F['verified_possible_assumptions']
 print(b,a,'native identity and each pair checked','coverage',len(Y),'of',2*len(I),'retractions',len(may),flush=True)
 out.append(dict(block=b,axis=a,cover_all_one_edits=len(Y)==2*len(I),covered=len(Y),retractions=may))
with open(f'FMM-A716-one-anchor-cover-independent{sys.argv[1] if len(sys.argv)>1 else ""}.json','x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
