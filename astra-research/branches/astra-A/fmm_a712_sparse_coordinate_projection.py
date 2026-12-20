"""Find rational separable retractions using only literal coordinate functionals and exact support."""
import json,itertools,collections,functools
from flint import fmpz_mat
from fractions import Fraction
A=json.load(open('FMM-A506-odd-denominator-four-core-alignment.json'));O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));Q=json.load(open(A['source']))
P=[[[int(Fraction(x))for x in q]for q in row]for row in A['global_lift']]
def loc(b):
 U=P[0][6*b:6*b+6]; W=P[2][6*b:6*b+6]
 V=P[1][9*b:9*b+9]if b<3 else [[sum(P[1][9*i+j][k]for i in range(3))for k in range(63)]for j in range(9)]
 return W,V,U
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def mask(L):return sum(1<<j for j in L)
def insert(x,G):
 while x:
  v=x.bit_length()-1
  if v not in G:G[v]=x;return True
  x^=G[v]
 return False
out=[]
for b in range(4):
 N=loc(b);H=[i for i in range(313)if i not in Q['cores'][b]['slots']];F=[]
 for k,T in enumerate(N):
  W=[]
  for j,C in enumerate(zip(*T)):
   u=mask(i for i,v in enumerate(C)if v%2)
   if not u:continue
   g=mask(i for i in H if O['uvw'[k]][i][j])
   W.append((j,u,g))
  F.append(W)
 for a in range(3):
  axes=[i for i in range(3)if i!=a];i,j=sorted(axes,key=lambda u:len(F[u]));U=list(F[i]);V=F[j];m=len(N[i]);n=len(N[j])
  U.sort(key=lambda t:(sum(bool(t[2]&w[2])for w in V),t[0]))
  G=[mask(j for j,w in enumerate(V)if not(t[2]&w[2]))for t in U]
  @functools.lru_cache(maxsize=20000)
  def second(h):
   P0={};Y=[]
   for j in bits(h):
    if insert(V[j][1],P0):Y.append(V[j][0])
   return Y
  count=0
  def rec(k,P,h,A):
   global count
   count+=1
   if len(second(h))!=n:return None
   if len(A)==m:return A,second(h)
   for l in range(k,len(U)-m+len(A)+1):
    S=P.copy()
    if not insert(U[l][1],S):continue
    V=rec(l+1,S,h&G[l],A+[U[l][0]])
    if V:return V
  out0=rec(0,{},(1<<len(V))-1,[])
  if out0:
   S0={k:[u for u in G]for k,G in zip((i,j),out0)}
   assert all(any(not any(O['uvw'[k]][u][l]for l in S0[k]) for k in axes)for u in H)
   dd=[int(fmpz_mat([[v[l]for l in S0[k]]for v in N[k]]).det())for k in axes]
   assert all(z%2 for z in dd)
   X=dict(block=b,axis=a,literal_sets=[S0[k]for k in axes],determinants=dd,nodes=count)
  else:X=dict(block=b,axis=a,literal_sets=None,nodes=count)
  print(X,flush=True);out.append(X)
with open('FMM-A712-sparse-coordinate-projection.json','x')as file:json.dump(out,file,indent=2);file.write('\n')
