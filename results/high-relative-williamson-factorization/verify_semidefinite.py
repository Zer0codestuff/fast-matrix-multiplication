from fractions import Fraction as F
import random,json
from collections import Counter
rng=random.Random(631926); st=Counter()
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
def jbank(r):return [[F(0)]*r+[-x for x in row]for row in eye(r)]+[row+[F(0)]*r for row in eye(r)]
def congr(A,X):return mm(tr(X),mm(A,X))
def cols(A,l):return rect(A,list(range(len(A))),l)
def cat(A,B):return [a+b for a,b in zip(A,B)]
def zeros(n,m):return [[F(0)]*m for _ in range(n)]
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
  s=K[1][0];assert s>0;return dg([1/s,F(1)])
 h=2*(n//4);l=list(range(h));r=list(range(h,n))
 A,F0,C=rect(K,l,l),rect(K,l,r),rect(K,r,r)
 T=mm(inv(A),F0);Schur=add(C,mm(tr(F0),T))
 L=eye(n)
 for i in l:
  for j in range(n-h):L[i][h+j]=-T[i][j]
 assert congr(K,L)==block(A,Schur)
 X=mm(L,block(correct(A),correct(Schur)));assert congr(K,X)==jstd(n)
 return X
def pow2(e):return F(2)**e
def normf2(A):return sum(x*x for r in A for x in r)
for f in range(0,4):
 for r in range(0,4):
  for s in range(0,3):
   n=2*(f+r+s)
   if not n:continue
   for rep in range(2):
    vals=[pow2(2*rng.randrange(-20,21)) for _ in range(f)]
    ms=[pow2(2*rng.randrange(-8,9)) for _ in range(r)]
    a0=[d for d in vals for _ in (0,1)]+[v for m in ms for v in (0,m)]+[F(0)]*(2*s)
    J=jstd(n);A0=dg(a0)
    P=eye(n)
    for _ in range(2*n):
     i,j=rng.sample(range(n),2);R=eye(n);R[i][j]=F(rng.randrange(-2,3),4);P=mm(P,R)
    P=mm(P,dg([pow2(rng.randrange(-12,13))for _ in range(n)]))
    Pi=inv(P);A=mm(tr(Pi),mm(A0,Pi));B=mm(tr(Pi),mm(J,Pi));I=eye(n)
    xr=list(range(2*f,2*(f+r),2));yr=[j+1 for j in xr];sr=list(range(2*(f+r),n));fr=list(range(2*f))
    if r:
     roots=[pow2((m.numerator.bit_length()-m.denominator.bit_length())//2)for m in ms]
     assert [z*z for z in roots]==ms
     V=eye(r);eta=F(1,2**14)
     for i in range(r):
      for j in range(r):V[i][j]+=eta*rng.randrange(-2,3)
     X=mm(cols(P,xr),mm(dg(roots),V))
     Y=mm(cols(P,yr),mm(dg([1/z for z in roots]),V))
     gauge=[[F(rng.randrange(-7,8),4)*pow2(rng.randrange(0,8))for j in range(r)]for i in range(r)]
     Y=add(Y,mm(cols(P,xr),gauge))
     if s:Y=add(Y,mm(cols(P,sr),[[F(rng.randrange(-5,6),4)for _ in range(r)]for _ in sr]))
     assert mm(B,X)==mm(A,Y) and mm(A,X)==zeros(n,r)
     # Literal realification theta-zero fixed-subspace projection, including anti-fixed mixing.
     xg=cat(X,zeros(n,r)); # columns not used for block stack; use explicit vector stacks below.
     XR=X+zeros(n,r);YR=zeros(n,r)+Y
     XI=zeros(n,r)+X;YI=sc(-1,Y)+zeros(n,r)
     H=block(zeros(n,n),zeros(n,n))
     for i in range(n):
      for j in range(n):H[i][n+j]=-B[i][j];H[n+i][j]=B[i][j]
     G=block(A,A);assert mm(H,XR)==mm(G,YR) and mm(H,XI)==mm(G,YI)
     Mix=[[F(rng.randrange(-4,5),4)for _ in range(r)]for _ in range(r)]
     Xmix=add(XR,mm(XI,Mix));Ymix=add(YR,mm(YI,Mix))
     XC=dg([F(1)]*n+[F(-1)]*n);YC=sc(-1,XC)
     assert sc(F(1,2),add(Xmix,mm(XC,Xmix)))==XR
     assert sc(F(1,2),add(Ymix,mm(YC,Ymix)))==YR
     st['conjugation_projection_entries']+=4*n*r
     M=congr(A,Y);C=congr(B,Y);Y=sub(Y,sc(F(1,2),mm(X,mm(inv(M),C))));X=mm(X,inv(M))
     W=cat(X,Y);Ji=jbank(r)
     assert congr(B,W)==Ji
     assert congr(A,W)==block(zeros(r,r),M)
     P_i=sub(I,mm(W,mm(inv(Ji),mm(tr(W),B))))
     assert mm(B,P_i)==mm(tr(P_i),B) and mm(A,P_i)==mm(tr(P_i),A)
     assert mm(P_i,W)==zeros(n,2*r)
     assert mm(B,X)==mm(A,mm(Y,inv(M)))
     BA=mm(inv(B),A);assert mm(BA,X)==zeros(n,r) and mm(BA,Y)==mm(X,M)
     assert close_sym(M,F(1,100))
     st['literal_chain_projection_cells']+=4*n*n;st['exact_nilpotent_chain_cells']+=2*n*r
    else:P_i=I;W=zeros(n,0);M=[]
    if s:
     U0=cols(P,sr)
     if r:U0=add(U0,mm(cols(P,xr),[[F(rng.randrange(-8,9),4)for _ in sr]for _ in xr]))
     U=mm(P_i,U0);Js=jstd(2*s)
     assert congr(B,U)==Js and mm(A,U)==zeros(n,2*s)
     P_s=sub(I,mm(U,mm(inv(Js),mm(tr(U),B))))
     assert mm(A,P_s)==A and mm(B,P_s)==mm(tr(P_s),B) and mm(P_s,P_i)==mm(P_i,P_s)
     st['simple_zero_projector_cells']+=3*n*n
    else:P_s=I;U=zeros(n,0)
    if f:
     roots=[pow2((d.numerator.bit_length()-d.denominator.bit_length())//2)for d in vals for _ in(0,1)]
     Wf=dg(roots);Wi=dg([1/x for x in roots]);D=mm(Wf,Wf);Lam=inv(D);Jf=jstd(2*f)
     RZ=mm(cols(P,fr),Wi)
     if r:
      RZ=add(RZ,mm(cols(P,yr),[[F(rng.randrange(-2,3),2**18)for _ in fr]for _ in yr]))
     if s:RZ=add(RZ,mm(cols(P,sr),[[F(rng.randrange(-5,6),4)for _ in fr]for _ in sr]))
     RY=mm(inv(B),mm(A,mm(RZ,mm(Lam,Jf))))
     RY=mm(P_s,mm(P_i,RY));RZ=mm(P_s,mm(P_i,RZ))
     assert mm(B,RY)==mm(A,mm(RZ,mm(Lam,Jf)))
     S0=mm(RY,Wf);K=congr(B,S0);Sf=mm(S0,correct(K))
     assert congr(B,Sf)==Jf and close_sym(congr(A,mm(Sf,Wi)),F(1,10))
     st['finite_paired_cells']+=n*len(fr);st['relative_finite_gram']+=len(fr)**2
    else:Sf=zeros(n,0)
    S=cat(cat(Sf,W),U)
    Jtot=block(block(jstd(2*f),jbank(r)),jstd(2*s))
    assert congr(B,S)==Jtot
    AT=congr(A,S)
    # Exact separation; empty blocks handled by slicing.
    Fd=list(range(2*f));Zd=list(range(2*f,2*f+r));Yd=list(range(2*f+r,2*f+2*r));Ud=list(range(2*f+2*r,n))
    for ix in Zd+Ud:assert all(not x for x in AT[ix])
    for i in Fd:
     for j in Yd:assert AT[i][j]==0
    if r:assert rect(AT,Yd,Yd)==M
    st['exact_total_alternating_cells']+=n*n;st['exact_metric_cross_cells']+=n*n;st['examples']+=1
print(json.dumps(dict(sorted(st.items())),indent=2))
