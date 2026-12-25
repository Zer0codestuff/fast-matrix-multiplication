from fractions import Fraction as F
import random,json
from collections import Counter
rng=random.Random(631925)
stats=Counter()
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def tr(A):return [list(r) for r in zip(*A)]
def mm(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)]for a in A]
def add(A,B):return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def sc(c,A):return [[c*x for x in a]for a in A]
def sub(A,B):return add(A,sc(-1,B))
def dg(a):return [[a[i] if i==j else F(0) for j in range(len(a))]for i in range(len(a))]
def block(A,B):
 n,m=len(A),len(B);return [r+[F(0)]*m for r in A]+[[F(0)]*n+r for r in B]
def rect(A,r,c):return [[A[i][j] for j in c]for i in r]
def inv(A):
 n=len(A);B=[r[:]+s for r,s in zip(A,eye(n))]
 for i in range(n):
  k=next(k for k in range(i,n)if B[k][i])
  B[i],B[k]=B[k],B[i];v=B[i][i];B[i]=[x/v for x in B[i]]
  for k in range(n):
   if k!=i:
    c=B[k][i];B[k]=[x-c*y for x,y in zip(B[k],B[i])]
 return [r[n:] for r in B]
def jstd(n):
 A=[[F(0)]*n for _ in range(n)]
 for i in range(0,n,2):A[i][i+1]=-1;A[i+1][i]=1
 return A
def congr(A,X):return mm(tr(X),mm(A,X))
def normf2(A):return sum(x*x for r in A for x in r)
def pd(A):
 B=[list(map(F,r)) for r in A]
 for i in range(len(B)):
  if B[i][i]<=0:return False
  for j in range(i+1,len(B)):
   for k in range(i+1,len(B)):B[j][k]-=B[j][i]*B[i][k]/B[i][i]
 return True
def close_sym(A,eta):
 n=len(A);I=eye(n)
 return pd(add(sub(A,I),sc(eta,I))) and pd(add(sub(I,A),sc(eta,I)))
def correct(K):
 n=len(K)
 if n==2:
  s=K[1][0];assert s>0;stats['pair_leaves']+=1
  X=dg([1/s,F(1)])
  assert congr(K,X)==jstd(2);return X
 h=2*(n//4);l=list(range(h));r=list(range(h,n))
 A,F0,C=rect(K,l,l),rect(K,l,r),rect(K,r,r)
 T=mm(inv(A),F0);Schur=add(C,mm(tr(F0),T))
 L=eye(n)
 for i in l:
  for j in range(n-h):L[i][h+j]=-T[i][j]
 assert congr(K,L)==block(A,Schur)
 stats['literal_schur_equalities']+=n*n
 X=mm(L,block(correct(A),correct(Schur)))
 assert congr(K,X)==jstd(n)
 stats['recursive_symplectic_equalities']+=n*n
 return X
def pow2(e):return F(2)**e
for n in (2,4,6,8,10):
 for rep in range(15):
  scales=[pow2(rng.randrange(-40,41)) for _ in range(n//2)]
  ws=[x for d in scales for x in (d,d)]
  W=dg(ws);Wi=dg([1/x for x in ws]);D=mm(W,W)
  lamin=[1/(x*x) for x in ws];Lam=dg(lamin);J=jstd(n)
  Kbase=mm(Lam,J)
  P=eye(n)
  for _ in range(2*n):
   i,j=rng.sample(range(n),2);R=eye(n);R[i][j]=F(rng.randrange(-2,3),4);P=mm(P,R)
  P=mm(P,dg([pow2(rng.randrange(-16,17)) for _ in range(n)]))
  Pi=inv(P);A=mm(tr(Pi),Pi);B=mm(tr(Pi),mm(Kbase,Pi))
  eta=F(1,2**18);Y=eye(n)
  for i in range(n):
   for j in range(n):
    Y[i][j]+=eta*min(F(1),lamin[j]/lamin[i])*rng.randrange(-2,3)
  Z=mm(Kbase,mm(Y,inv(Kbase)));RY,RZ=mm(P,Y),mm(P,Z)
  assert mm(B,RY)==mm(A,mm(RZ,Kbase))
  stats['exact_paired_relation_entries']+=n*n
  M=mm(tr(RY),mm(A,RZ));S0=mm(RY,W);K=congr(B,S0)
  assert K==mm(W,mm(M,mm(Wi,J)))==mm(J,mm(Wi,mm(tr(M),W)))
  assert mm(W,mm(K,Wi))==mm(J,tr(M))
  assert mm(Wi,mm(K,W))==mm(M,J)
  stats['grade_similarities']+=4*n*n
  for i in range(n):
   for j in range(n):
    assert abs(K[i][j]-J[i][j])<=max(abs(x)for r0 in sub(M,eye(n))for x in r0)*min(ws[i]/ws[j],ws[j]/ws[i])
  E=correct(K);S=mm(S0,E)
  assert congr(B,S)==J;stats['literal_final_symplectic_entries']+=n*n
  assert normf2(sub(E,eye(n)))<F(1,20)**2
  assert normf2(sub(mm(W,mm(E,Wi)),eye(n)))<F(1,20)**2
  assert close_sym(congr(A,mm(S,Wi)),F(1,10))
  stats['weighted_correction_norms']+=2;stats['relative_energy_ldl']+=2;stats['examples']+=1
# Exact positive complex-half-frame and graph structure identities:
for n in (2,4,6,8):
 for _ in range(12):
  O=eye(n)
  for z in range(2*n):
   i,j=rng.sample(range(n),2);R=eye(n);R[i][i]=R[j][j]=F(3,5);R[i][j]=F(-4,5);R[j][i]=F(4,5);O=mm(O,R)
  J=jstd(n);K=congr(J,O);assert mm(K,K)==sc(-1,eye(n))
  U=[[O[2*j][i] for j in range(n//2)] for i in range(n)]
  V=mm(K,U)
  assert mm(tr(U),U)==eye(n//2) and mm(tr(V),V)==eye(n//2)
  assert mm(tr(U),V)==sc(0,eye(n//2)) and mm(K,V)==sc(-1,U)
  stats['complex_half_frame_checks']+=4*n*n
  # alpha,beta rational exact Pythagorean factors; within each original pair, commute with J.
  aa=[];bb=[]
  for j in range(n//2):
   t=pow2(rng.randrange(-30,1));x=(1-t*t)/(1+t*t);y=2*t/(1+t*t)
   aa += [x,x];bb += [y,y]
  assert add(mm(dg(aa),mm(J,dg(aa))),mm(dg(bb),mm(J,dg(bb))))==J
  assert congr(add(mm(dg(aa),mm(J,dg(aa))),mm(dg(bb),mm(J,dg(bb)))),O)==K
  stats['graph_complex_structure_entries']+=2*n*n
print(json.dumps(dict(sorted(stats.items())),indent=2))
