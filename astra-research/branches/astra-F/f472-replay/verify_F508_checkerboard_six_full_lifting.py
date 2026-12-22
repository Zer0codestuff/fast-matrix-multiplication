"""Exact six-independent checkerboard strip certificate (not fitted rank factors)."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
from hashlib import sha256
import json,sys
p=Path(__file__).parent
P=p/'verify_F482_D887_exact_D956_gauge.py'
base=P.read_text().split('styles=')[0]
base=base.replace("C=MPC.get(('u','v'),'lex')","C=MPC.get(('x0','y0','x1','y1','x2','y2'),'lex')").replace('uv=C.gens();u,v=uv;','uv=C.gens();u,v=uv[:2];')
H=globals().copy();H['__file__']=str(P);exec(compile(base,str(P),'exec'),H)
P=p/'scout_F474_rank16_native_ranktwo_augmented.py'
G=globals().copy();G['__file__']=str(P);exec(compile(P.read_text().split('Z=[]\nfor t0')[0],str(P),'exec'),G)
A0=H['T'];A1=H['E'];F=H['F'];CC=H['C'];D=H['D']
QP=H['Q'];z=F(0);one=F(1);B0=(-1,)*6
var=list(map(F,H['uv']));src=G['H'];J=G['IX'];xyz=src['P0']
def ev(f):
 d=f.b(*B0);assert d
 return f.a(*B0)/d
def grref(A,n):
 W=[r[:]for r in A];J=[]
 for j in range(n):
  k=next((k for k in range(len(J),len(A))if W[k][j] and ev(W[k][j])),None)
  if k is None:continue
  i=len(J);J.append(j)
  W[i],W[k]=W[k],W[i];h=W[i][j];W[i]=[x/h for x in W[i]]
  for k in range(len(W)):
   if k==i:continue
   h=W[k][j]
   if h:W[k]=[x-h*y for x,y in zip(W[k],W[i])]
 assert all(not w for row in W[len(J):]for w in row)
 return W[:len(J)],J
def orth(A,n):
 R,J=grref(A,n)
 out=[]
 for j in range(n):
  if j in J:continue
  x=[F(int(i==j))for i in range(n)]
  for i,k in enumerate(J):x[k]=-R[i][j]
  out.append(x)
 return out
def inv(A):
 n=len(A)
 W,J=grref([r[:]+[F(int(i==j))for j in range(n)]for i,r in enumerate(A)],n)
 assert J==list(range(n));return [r[n:]for r in W]
def mm(A,B):
 return [[sum((a*b for a,b in zip(u,v)if a and b),z)for v in zip(*B)]for u in A]
def trans(A):return list(map(list,zip(*A)))
def arr(A,n):return [A[i:i+n]for i in range(0,len(A),n)]
def pmm(A,B):
 return [[sum((a*b for a,b in zip(u,v)if a and b),H['zero'])for v in zip(*B)]for u in A]
def clear(Q):
 d=H['one']
 for w in Q:d=d*(w.b//d.gcd(w.b))
 return [w.a*(d//w.b)for w in Q],d
def reduce_polys(A):
 g=H['zero']
 for x in A:
  if x:
   g=x if not g else g.gcd(x)
   if g.total_degree()==0:return A
 assert g
 return [x//g for x in A]
def normalized_proj(a,x,y):
 g=A1[a];b=sum(g['gauge_right_idempotent'],[]);t=x-1
 G0=[t*int(i%5==0)+(1-t)*q for i,q in enumerate(b)]
 H0=[F(int(i%5==0))+(t-1)*q for i,q in enumerate(b)]
 S=[]
 for k in A0[a]['slot_projectors']:
  A=[H['pt'](f,x,y)for f in k['outer_numerator']]
  D=H['pt'](k['trace_denominator'],x,y)
  if g['transpose_for_sparse']:A=H['tp'](A)
  A=H['mm'](H['mm'](G0,A),H0)
  if g['transpose_for_sparse']:A=H['tp'](A)
  S.extend([q/(t*D)for q in A])
 w,d=clear(S)
 return arr(w,16),d
def target(P,O):
 V=[]
 dd=O[0][1]*O[1][1]*O[2][1];S=[o[0]for o in O]
 for i,j,k in P:
  a,l=divmod(i,4);b,n=divmod(j,4);c,w=divmod(k,4)
  m=(4*a+w,4*b+l,4*c+n)
  z=dd*int((i,j,k)in src['N'])
  U=[j1[m[0]]*j2[m[1]]*j3[m[2]]for j1,j2,j3 in zip(*S)if j1[m[0]] and j2[m[1]] and j3[m[2]]]
  V.append(z-sum(U,H['zero']))
 return V
def movetape(a,key,slots,x,y):
 # Inverse D887 local-coordinate map and exact symbolic conjugacy from F482.
 r=y/(y-1)
 u=r*(1-F(1)/x)-1 if a==0 else r*(1-x)-1
 v=-r*(1+F(1)/x)/F(2) if a==0 else -r*(1+x)/F(2)
 P0=p/'verify_F482_D887_exact_D956_gauge.json';raw=P0.read_bytes()
 assert sha256(raw).hexdigest()=='86ea2c321461e42dbe3228e8b21f7f36c33127a95aa99fa6918917fa6998211f'
 S0=json.loads(raw)[a]['conjugating_matrix']
 def evalstr(q):
  return H['pt'](q.replace('u','x').replace('v','y'),u,v)
 M0=arr([evalstr(f)/evalstr(g)for f,g in S0],4)
 if a==2:M0=inv(M0)
 X=D['local_vertex_tapes'][a];g=X['scale'];T={}
 d=F(g)*sum((q*u**i*v**j for (i,j),q in D['denominators'][a]),z)
 offset=dict((s,32+2*(s-32))for s in slots)
 for s in slots:
  q0=offset[s]
  W=[z]*8
  for (i,j),items in X[key]:
   e=u**i*v**j
   for k,q in items:
    if 4*q0<=k<4*q0+8:W[k-4*q0]+=q*e
  V=arr([q/d for q in W],4)
  T[s-32]=trans(mm(M0,trans(V)))if a==0 else mm(V,M0)
 return T
if len(sys.argv)>3:
 var=list(map(lambda s:F(QP(s)),sys.argv[3].split(',')))
 assert len(var)==6
groups=[[[0,10],[1,8],[4,13],[7,11]], [[2,6],[3,15],[5,9],[12,14]]]
O=[normalized_proj(a,*var[2*a:2*a+2])for a in range(3)]
OF=[normalized_proj(a,F(-1),F(-1))for a in range(3)]
print('normalized projectors cleared',flush=True)
TF=target(J,O)
print('full polynomial native residual coefficients',len(TF),flush=True)
for a in range(3):
 S=O[:];S[(a+2)%3]=OF[(a+2)%3]
 FL=target([G['IX'][k]for i in range(16)for k in G['fidx'][a][i]],S)
 X=arr([F(q)for q in FL],8);C=inv([X[i]for i in G['axes'][a]])
 L=mm(X,C)
 rows=[]
 b,c=(a+1)%3,(a+2)%3
 for i in range(16):
  R=[]
  for j,k in product(range(16),repeat=2):
   p0=[0]*3;p0[a],p0[b],p0[c]=i,j,k
   R.append(TF[256*p0[0]+16*p0[1]+p0[2]])
  rows.append(R)
 n=0
 for i in range(16):
  if i in G['axes'][a]:continue
  P,d=clear(L[i])
  for j in range(256):
   v=sum((P[k]*rows[q][j]for k,q in enumerate(G['axes'][a])if P[k] and rows[q][j]),H['zero'])
   assert d*rows[i][j]==v,(a,i,j)
   n+=1
 print('mode',a,n,'exact native coefficients recovered from the eight axes rows',flush=True)
print('Native lifting independent full six check passed.',flush=True)
