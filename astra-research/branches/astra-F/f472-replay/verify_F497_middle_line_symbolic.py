"""Interpolate candidates, then verify the exact middle slice x=-1 over its two-square-root ring."""
from pathlib import Path
from fractions import Fraction as Q0
from itertools import product,combinations,permutations
from hashlib import sha256
from collections import Counter
import json,sys
from flint import fmpq as Q,fmpq_poly as QP,fmpq_mat as M
p=Path(__file__).parent
P=p/'verify_F482_D887_exact_D956_gauge.py'
H=globals().copy();H['__file__']=str(P);exec(compile(P.read_text().split('styles=')[0],str(P),'exec'),H)
P=p/'scout_F474_rank16_native_ranktwo_augmented.py'
G=globals().copy();G['__file__']=str(P);exec(compile(P.read_text().split('Z=[]\nfor t0')[0],str(P),'exec'),G)
A0=H['T'];A1=H['E'];F=H['F'];CC=H['C'];u,v=H['uv'];x=F(-1);y=F(v)
z=F(0);one=F(1)
U=(1-y)/F(2);V=y*(y-1)/F(2)
class R:
 def __init__(s,a=0):
  if isinstance(a,R): s.a=a.a
  elif isinstance(a,(list,tuple)):s.a=tuple(v if isinstance(v,F)else F(v)for v in a)
  else:s.a=(a if isinstance(a,F)else F(a),z,z,z)
 def __add__(a,b):
  if not isinstance(b,R):b=R(b)
  return R([x+y for x,y in zip(a.a,b.a)])
 __radd__=__add__
 def __neg__(a):return R([-w for w in a.a])
 def __sub__(a,b):return a+-R(b)
 def __mul__(a,b):
  if not isinstance(b,R):b=R(b)
  c=[z,z,z,z]
  for i,s in enumerate(a.a):
   if not s:continue
   for j,t in enumerate(b.a):
    if not t:continue
    q=s*t;h=i&j
    if h&1:q*=U
    if h&2:q*=V
    c[i^j]+=q
  return R(c)
 __rmul__=__mul__
 def __bool__(a):return any(a.a)
 def __eq__(a,b):return a.a==R(b).a
 def out(a):return [[[[list(map(int,k)),str(w)]for k,w in v.a.to_dict().items()],[[list(map(int,k)),str(w)]for k,w in v.b.to_dict().items()]]for v in a.a]
def ratpoly(Y,X):
 if not any(Y):return [Q(0)],[Q(1)]
 n=len(Y)
 for d in range(n-1):
  for j in range(d+1):
   k=d-j
   rows=[[x**i for i in range(j+1)]+[-y*x**i for i in range(k+1)]for x,y in zip(X,Y)]
   A,r=M(rows).rref();l=d+2
   if r!=l-1:continue
   I=[next(i for i in range(l)if A[s,i])for s in range(r)]
   ff=next(i for i in range(l)if i not in I)
   a=[Q(0)]*l;a[ff]=Q(1)
   for s,i in enumerate(I):a[i]=-A[s,ff]
   q,r=QP(a[:j+1]),QP(a[j+1:])
   if r and all(r(x) and q(x)==y*r(x)for x,y in zip(X,Y)):return q.coeffs(),r.coeffs()
 raise ValueError(f'not enough points {n}, data {Y}')
def pol(c):return CC.from_dict({(0,i):x for i,x in enumerate(c)})
P=p/'scout_F495_samples_p7_d70_xbase.json';raw=P.read_bytes();data=[e for e in json.loads(raw)if not e['missing']]
xx=[Q(z['y'])for z in data]
W=[];stats=Counter()
for j,h in enumerate(data[0]['guessed_square_root_labels']):
 w=[z,z,z,z]
 for i in range(2 if h else 1):
  yy=[Q(e['coords'][j][i])for e in data]
  f,g=ratpoly(yy,xx)
  stats[len(f)-1,len(g)-1]+=1
  w[h if i else 0]=F(pol(f),pol(g))
 W.append(R(w))
print('samples',len(data),'degree profile',stats,flush=True)
B=G['atoms'](W);src=G['H'];J=G['IX'];xyz=src['P0']
O=[]
for a in range(3):
 x=F(-1); y=F(v)if a==1 else F(-1)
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
  S.append([q/(t*D)for q in A])
 O.append(S)
def target(P):
 U=[]
 for i,j,k in P:
  a,l=divmod(i,4);b,n=divmod(j,4);c,w=divmod(k,4)
  U.append(F(int((i,j,k)in src['N']))-sum(h[4*a+w]*s[4*b+l]*t[4*c+n]for h,s,t in zip(*O)))
 return U
T=target(xyz)
for (i,j,k),t in zip(src['IX'],T):
 assert sum(u[i]*v[j]*w[k]for u,v,w in B)==t,((i,j,k),t.str())
print('all 512 concise symbolic Brent exact',flush=True)
# Independently verify the full physical Tucker factorization and rank profile.
def inv(A):
    n=len(A)
    W=[r[:]+[F(int(i==j))for j in range(n)]for i,r in enumerate(A)]
    for i in range(n):
        k=next(j for j in range(i,n)if W[j][i])
        W[i],W[k]=W[k],W[i]
        h=W[i][i];W[i]=[x/h for x in W[i]]
        for j in range(n):
            if i==j:continue
            h=W[j][i]
            if h:W[j]=[x-h*y for x,y in zip(W[j],W[i])]
    return [r[n:]for r in W]
def MM(A,B):
    return [[sum(q*w for q,w in zip(x,y)if q and w)for y in zip(*B)]for x in A]
TF=target(J)
L=[]
for a in range(3):
    K=[[TF[i]for i in l]for l in G['fidx'][a]]
    P=inv([K[j]for j in G['axes'][a]])
    L.append(MM(K,P))
C0=[[[T[64*i+8*j+k]for k in range(8)]for j in range(8)]for i in range(8)]
C1=[MM(L[1],A)for A in C0]
C2=[MM(A,list(map(list,zip(*L[2]))))for A in C1]
for (i,j,k),t in zip(J,TF):
    got=sum(q*C2[l][j][k]for l,q in enumerate(L[0][i])if q and C2[l][j][k])
    assert F(got)==t if not isinstance(got,F)else got==t
print('all 4096 full-to-concise reconstruction identities',flush=True)
Bnative=[[[sum((R(w)*u for u,w in zip(row,r[a])if u and w),R())for row in L[a]]for a in range(3)]for r in B]
assert not any(G['minors'](Bnative))
print('all 192 native Schur identities',flush=True)
out=p/'verify_F497_middle_line_symbolic.json'
out.write_text(json.dumps(dict(samples_sha256=sha256(raw).hexdigest(),coefficient_degree_profile={str(k):w for k,w in stats.items()},
    middle_x=-1,radical_squares=['(1-y)/2','y*(y-1)/2'],axis_projections=G['axes'],
    exact_symbolic_Brent=512,exact_native_Tucker=4096,exact_native_rank_minors=192,coordinate_variables=G['J'],normalization_pivots=src['Piv'],
    projected_factors=[[[w.out() if isinstance(w,R)else R(w).out()for w in u]for u in r]for r in B]),indent=2)+'\n')
print(sha256(out.read_bytes()).hexdigest())
