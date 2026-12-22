"""Generate and independently verify a full native rational 48 tape with all six palettes moved."""
from pathlib import Path
from itertools import product,combinations,permutations
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt,prod
import sys,json
from flint import fmpq as Qf,fmpq_mat as M
p=Path(__file__).parent
P=p/'scout_F510_elliptic_planes_fully_moved_rational_palettes.json'
raw=P.read_bytes();assert sha256(raw).hexdigest()=='4e7884dc453f2c5572ce953aeef3c635349dfc19135c80bd4c29c6f479c74ee5'
t=json.loads(raw)[int(sys.argv[3])if len(sys.argv)>3 else 0]['t']
assert all(Q(q)not in (-1,0,1)for q in t)
sys.argv[3:]=[','.join(t)]
P=p/'verify_F507_checkerboard_full_six.py'
Z=globals().copy();Z['__file__']=str(P);exec(compile(P.read_text().split('Z=[]\nfor a,i')[0],str(P),'exec'),Z)
t=list(map(Q,t));p0=p
def fq(v):return Qf(v.numerator,v.denominator)
def sq(v):return Q(int(v.numerator),int(v.denominator))
def M0(X):return M([[fq(q)for q in r]for r in X])
def m(x):return sq(x(*Z['B0']))
def project(W):
 d,s,c,_=Z['choose'](W)
 U=M0([[m(W[j][k])for k in s]for j in range(len(W))])
 V=M0([[m(W[j][k])for k in s]for j in d])
 return d,U*V.inv()
def root(q):
 n,d=q.numerator,q.denominator
 assert n>=0
 a,b=isqrt(n),isqrt(d)
 assert a*a==n and b*b==d,(q,n,d)
 return Q(a,b)
def lift(A,Vs):return list(map(sq,(A*M([[fq(v)]for v in Vs])).entries()))
def eig(A):
 c=sq(A[0,0]+A[1,1]);d=sq(A.det())
 r=root(c*c-4*d);assert r
 lam=sorted([(c+r)/2,(c-r)/2]);V=[]
 for l in lam:
  R=A-fq(l)*M([[1,0],[0,1]])
  a,b=next((sq(R[i,0]),sq(R[i,1]))for i in range(2)if R[i,0]or R[i,1])
  u,v=-b,a
  assert not any((R*M([[fq(u)],[fq(v)]])).entries())
  V.append((u,v))
 return lam,M0(list(zip(*V)))
G=Z['G'];AA=Z['A'];BB=Z['B'];O=Z['O']
w=[];sizes=[]
for a,i in product(range(2),range(4)):
 I=[2*j+k for j,k in product(range(4),range(2))if(i+j)%2==1-a]
 if a==0:S=[[[AA[k][2*i+s][j]for k in range(8)]for j in I]for s in range(2)]
 else:S=[[[AA[k][j][2*i+s]for k in range(8)]for j in I]for s in range(2)]
 Q1=[[S[i][j][k]for i,k in product(range(2),range(8))]for j in range(4)]
 Q2=[[S[i][j][k]for i,j in product(range(2),range(4))]for k in range(8)]
 J,L1=project(Q1);K,L2=project(Q2)
 M0a,M1a=[M0([[m(S[i][j][k])for j in J]for i in range(2)])for k in K]
 C=[[Q(1),Q(0)],[Q(0),Q(1)]]
 if not M0a.det():M0a=M0a+M1a;C[1]=[Q(-1),Q(1)]
 if not M0a.det():M0a,M1a=M1a,M0a;C=C[::-1]
 assert M0a.det()
 lm,X=eig(M1a*M0a.inv());Y=X.inv()*M0a
 W=[]
 for h,l in enumerate(lm):
  Va=[Q(0)]*8;Vb=Va[:]
  for j in range(2):Va[2*i+j]=sq(X[j,h])
  for j,v in zip(I,lift(L1,[sq(Y[h,k])for k in range(2)])):Vb[j]=v
  Vc=lift(L2,[u+l*v for u,v in zip(*C)])
  W.append([Va,Vb,Vc]if a==0 else [Vb,Va,Vc])
 for j,k,h in product(range(2),range(4),range(8)):
  vals=sum(v[a][2*i+j]*v[1-a][I[k]]*v[2][h]for v in W)
  assert vals==m(S[j][k][h])
 w.extend(W)
 sizes.append((a,i,len(W)))
B=[M0([[m(q)for q in r]for r in X]).inv()for X in BB]
scale=1/prod(m(q[1])for q in O)
C=[[list(lift(B[0],x)),list(lift(B[1],y)),z]for x,y,z in w]
for z in C:z[0]=[u*scale for u in z[0]]
T=G['target'](t,G['IX'])
L,_=G['maps'](t,T)
S=[[[sum(x*y for x,y in zip(r,z[a]))for r in L[a]]for a in range(3)]for z in C]
# Reconstruct the 32 exterior whole atoms independently from their normalized cyclic contractions.
F=[]
for i in range(32):
 X=[]
 for R,d in O:
  A=[m(q)/m(d)for q in R[i]]
  a,b=next((a,b)for a,b in product(range(4),repeat=2)if A[4*a+b])
  L0=[A[4*j+b]/A[4*a+b]for j in range(4)]
  R0=A[4*a:4*a+4]
  assert [u*v for u,v in product(L0,R0)]==A
  X.append((L0,R0))
 F.append([[u*v for u,v in product(X[a][0],X[(a+1)%3][1])]for a in range(3)])
ALL=F+S
assert len(ALL)==48
for x in ALL:assert all(any(r)for r in x)
for (i,j,k),r in zip(G['IX'],T):
 assert sum(x[i]*y[j]*z[k]for x,y,z in S)==r
 got=sum(x[i]*y[j]*z[k]for x,y,z in ALL)
 assert got==int((i,j,k)in G['H']['N'])
R=[[M0([a[i:i+4]for i in range(0,16,4)]).rank()for a in z]for z in ALL]
a=sum(any(r!=2 for r in z)for z in R[32:])
out=p0/'verify_F511_fully_moved_native_rational48.json'
out.write_text(json.dumps(dict(palette=list(map(str,t)),rank_one_exterior_count=32,core_count=16,direct_full_Brent=4096,direct_residual_Brent=4096,full_matrix_rank_profile=R,
  physical_rank2_core_slots=16-a,slots=[[[str(v)for v in a]for a in z]for z in ALL],discriminant_cover_candidate=sha256(raw).hexdigest()),indent=2)+'\n')
print(sha256(out.read_bytes()).hexdigest(),t,'verified 4096+4096, core rank-two slots',16-a,flush=True)
