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
B=[]
for a in range(2):
 S=O[:];S[(a+2)%3]=OF[(a+2)%3]
 FL=target([G['IX'][k]for i in range(16)for k in G['fidx'][a][i]],S)
 X=arr([F(q)for q in FL],8);C=inv([X[i]for i in G['axes'][a]])
 L=mm(X,C)
 print('concise lift mode',a,flush=True)
 a0=2*a
 W=movetape(a0,'L_channels'if a==0 else 'R_channels',[i+32 for pair in groups[a]for i in pair],*var[2*a0:2*a0+2])
 flag=[]
 for pair in groups[a]:
  # Both slots in the pair have the same physical moving two-plane.
  N=orth(W[pair[0]]+W[pair[1]],4);assert len(N)==2
  U=[[sum((N[j][k]*L[4*k+i if a==0 else 4*i+k][h]for k in range(4)),z)for h in range(8)]for j,i in product(range(2),range(4))]
  V=orth(U,8);assert len(V)==2
  flag.extend(V)
 V=inv(trans(flag));V=[reduce_polys(clear(r)[0])for r in V]
 B.append(V)
 print('moving pair frame',a,flush=True)
T=target(xyz,O)
A=[pmm(pmm(B[0],[[T[64*i+8*j+k]for j in range(8)]for i in range(8)]),trans(B[1]))for k in range(8)]
print('transformed 512 polynomial entries',flush=True)
def d2(A):return A[0][0]*A[1][1]-A[0][1]*A[1][0]
def choose(B):
 for i in combinations(range(len(B)),2):
  for j in combinations(range(len(B[0])),2):
   C=[[B[r][s]for s in j]for r in i]
   q=d2(C)
   if q and q(*B0):return i,j,C,q
 raise AssertionError('rank below2')
def check_rank2(A):
 (i,j),(k,l),((a,b),(c,d)),det=choose(A)
 for r,W in enumerate(A):
  if r in (i,j):continue
  x=W[k]*d-W[l]*c;y=W[l]*a-W[k]*b
  for s,w in enumerate(W):
   if s in (k,l):continue
   assert det*w==x*A[i][s]+y*A[j][s],(r,s)
 return (i,j)
def discr(S,J,K):
 A,B=[[[S[i][j][k]for j in J]for i in range(2)]for k in K]
 if not d2(A)(*B0):A=[[v+w for v,w in zip(x,y)]for x,y in zip(A,B)]
 if not d2(A)(*B0):A,B=B,A
 c=d2(A);z=d2(B)
 b=A[0][0]*B[1][1]+A[1][1]*B[0][0]-A[0][1]*B[1][0]-A[1][0]*B[0][1]
 assert c and c(*B0)
 return b*b-4*c*z
Z=[]
for a,i in product(range(2),range(4)):
 I=[2*j+k for j,k in product(range(4),range(2))if (i+j)%2==1-a]
 if a==0:L=[A[k][2*i+s][j]for s,j,k in product(range(2),I,range(8))]
 else:L=[A[k][j][2*i+s]for s,j,k in product(range(2),I,range(8))]
 L=reduce_polys(L);S=[[[L[32*i+8*j+k]for k in range(8)]for j in range(4)]for i in range(2)]
 Q1=[[S[i][j][k]for i,k in product(range(2),range(8))]for j in range(4)]
 Q2=[[S[i][j][k]for i,j in product(range(2),range(4))]for k in range(8)]
 J=check_rank2(Q1);K=check_rank2(Q2)
 q=discr(S,J,K)
 c,U=q.factor();V=CC.constant(c);factors=[]
 for w,k in U:
  if k%2:V*=w;factors.append(str(w))
 assert q(*B0)
 print('direct full-palette rank222 strip',a,i,'disc.degree',q.total_degree(),'squareclass',str(V),flush=True)
 Z.append(dict(a=a,i=i,mode1_projection=J,mode2_projection=K,disc_degree=int(q.total_degree()),disc_squareclass=str(V),odd_discriminant_factors=factors))
P=p/('verify_F507_checkerboard_full_six.json'if len(sys.argv)==3 else 'verify_F507_numeric_checkerboard_full_six.json')
P.write_text(json.dumps(Z,indent=2)+'\n')
print(sha256(P.read_bytes()).hexdigest())
