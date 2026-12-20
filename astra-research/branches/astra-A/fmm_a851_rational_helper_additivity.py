"""Exact rational additivity census for up to three helpers, with safe binary prefilter."""
import collections,itertools,json,math
from fractions import Fraction
import sympy as sp,flint
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A787-unrestricted-active-14-rank.json'))['component']
D=[49,63,63]
A=[[tuple(v)for v in O[k]]for k in 'uvw']
B=[]
def norm(U):
 g=math.gcd(*U)
 if not g:return tuple(U)
 if next(x for x in U if x)<0:g=-g
 return tuple(x//g for x in U)
for k in range(3):
 M=sp.Matrix([A[k][i]for i in I])
 R,P=M.rref();assert len(P)==[11,9,8][k]
 B.append((P,[tuple(Fraction(x)for x in r)for r in R[:len(P),:].tolist()]))
def red(X,B):
 P,R=B
 Y=[Fraction(x)for x in X]
 for j,v in zip(P,R):
  if Y[j]:
   c=Y[j];Y=[x-c*y for x,y in zip(Y,v)]
 h=math.lcm(*(x.denominator for x in Y))
 return norm([int(h*x)for i,x in enumerate(Y)if i not in P])
C=[[red(x,b)for x in V]for V,b in zip(A,B)]
Q=[j for j in range(313)if j not in I]
assert all(sum(any(C[k][i])for k in range(3))>=2 for i in Q)
def rank0(V):
 U=list(V)
 if not U:return 0
 if len(U)<=2:return len(set(norm(u)for u in U if any(u)))
 return flint.fmpz_mat(U).rank()
def coloop(S,j,k):
 p=[C[k][i]for i in S if i!=j]
 b=rank0(p)
 return rank0(p+[C[k][j]])>b
def batch(S):
 for a in range(3):
  b,c=[k for k in range(3)if k!=a];h=len(S)
  if rank0(C[a][j]for j in S)!=h:continue
  for x in range(1<<h):
   U=[j for i,j in enumerate(S)if x>>i&1];V=[j for j in S if j not in U]
   if rank0(C[b][j]for j in U)!=rank0(A[b][j]for j in U):continue
   if rank0(C[c][j]for j in V)!=rank0(A[c][j]for j in V):continue
   return a,x
 return None
def check(S):
 for j in S:
  if sum(coloop(S,j,k)for k in range(3))>=2:return 'peel',j
 W=batch(S)
 if W:return 'batch',W
 return 'open',None
out={}
for h in (2,3):
 J=itertools.combinations(Q,h)if h==2 else (tuple(map(int,s.split()))for s in open('FMM-A850-rational-triple-prefilter-summary.log').read().splitlines()[1:]if s.strip())
 C0=collections.Counter();R0=[];op=[]
 for S in J:
  r,w=check(S);C0[r]+=1
  if r!='peel':R0.append([S,r,w])
  if r=='open':op.append(S)
 out[h]=dict(stats=C0,exceptional=R0,open=op)
 print(h,'exact Q checks',sum(C0.values()),'stats',dict(C0),'open',op[:30],flush=True)
with open('FMM-A851-rational-helper-additivity.json','x')as file:
 json.dump(dict(packet=I,result=out,binary_prefilter_soundness='Full binary modal rank of packet+helpers bounds rational modal rank, while base modal ranks agree. Two full binary quotient modes make every helper peelable over the rationals.'),file,indent=2);file.write('\n')
