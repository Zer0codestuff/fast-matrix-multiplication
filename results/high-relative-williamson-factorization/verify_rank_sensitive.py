from fractions import Fraction as F
import random,json
from collections import Counter
rng=random.Random(631931); S=Counter()
def eye(n):return [[F(i==j) for j in range(n)]for i in range(n)]
def z(n,m):return [[F(0)]*m for i in range(n)]
def tr(A):return [list(r) for r in zip(*A)]
def mm(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)]for a in A]
def sc(c,A):return [[c*x for x in a]for a in A]
def add(A,B):return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def sub(A,B):return add(A,sc(-1,B))
def cat(A,B):return [a+b for a,b in zip(A,B)]
def dg(a):return [[a[i] if i==j else F(0) for j in range(len(a))]for i in range(len(a))]
def rect(A,r,c):return [[A[i][j]for j in c]for i in r]
def cols(A,c):return rect(A,list(range(len(A))),c)
def block(A,B):
 return [r+[F(0)]*len(B)for r in A]+[[F(0)]*len(A)+r for r in B]
def J(n):
 A=z(n,n)
 for i in range(0,n,2):A[i][i+1]=-1;A[i+1][i]=1
 return A
def Jbank(k):return [[F(0)]*k+[-x for x in row]for row in eye(k)]+[row+[F(0)]*k for row in eye(k)]
def cg(A,V):return mm(tr(V),mm(A,V))
def inv(A):
 n=len(A);B=[r[:]+s for r,s in zip(A,eye(n))]
 for i in range(n):
  k=next(k for k in range(i,n)if B[k][i]);B[i],B[k]=B[k],B[i];v=B[i][i];B[i]=[x/v for x in B[i]]
  for k in range(n):
   if k!=i:
    c=B[k][i];B[k]=[x-c*y for x,y in zip(B[k],B[i])]
 return [r[n:]for r in B]
def piv(A,p=None):
 if not A or not A[0]:return []
 if p is None:B=[r[:]for r in A]
 else:B=[[x.numerator*pow(x.denominator,-1,p)%p for x in row]for row in A]
 n,m=len(B),len(B[0]);I=[]
 for j in range(m):
  k=next((k for k in range(len(I),n)if B[k][j]),None)
  if k is None:continue
  i=len(I);B[i],B[k]=B[k],B[i];v=B[i][j]
  if p is None:B[i]=[x/v for x in B[i]]
  else:B[i]=[x*pow(v,-1,p)%p for x in B[i]]
  for k in range(i+1,n):
   c=B[k][j]
   if p is None:B[k]=[x-c*y for x,y in zip(B[k],B[i])]
   else:B[k]=[(x-c*y)%p for x,y in zip(B[k],B[i])]
  I.append(j)
 return I
def pd(A):
 B=[r[:]for r in A]
 for i in range(len(B)):
  if B[i][i]<=0:return False
  for j in range(i+1,len(B)):
   for k in range(i+1,len(B)):B[j][k]-=B[j][i]*B[i][k]/B[i][i]
 return True
def near(A,t=F(1,20)):
 I=eye(len(A));return pd(add(sub(A,I),sc(t,I))) and pd(add(sub(I,A),sc(t,I)))
def near_op(A,t=F(1,20)):
 D=sub(A,eye(len(A)));return pd(sub(sc(t*t,eye(len(D))),mm(tr(D),D)))
def correct(K,kind):
 n=len(K)
 if n==0:return []
 if n==2:
  s=K[1][0];assert s;return dg([1/s,F(1)])
 h=2*(n//4);l=list(range(h));r=list(range(h,n));A,B,C=rect(K,l,l),rect(K,l,r),rect(K,r,r)
 X=mm(inv(A),B);T=add(C,mm(tr(B),X));L=eye(n)
 for i in l:
  for j in range(n-h):L[i][h+j]=-X[i][j]
 assert cg(K,L)==block(A,T);V=mm(L,block(correct(A,kind),correct(T,kind)))
 assert cg(K,V)==J(n);S[kind]+=n*n
 return V
def select_pairs(A,axis):
 # A is a J-invariant bank, columns (or rows) in consecutive pairs.
 if axis=='row':A=tr(A)
 sel=[]
 for i in range(0,len(A[0]),2):
  cand=sel+[i,i+1]
  if len(piv(cols(A,cand)))==len(cand):sel=cand
 return sel
def shear(n,which):
 M=eye(n);m=n//2
 for i in range(m):
  for j in range(i,m):
   v=F(rng.randrange(-2,3));a,b=(0,1)if which else(1,0)
   M[2*i+a][2*j+b]=M[2*j+a][2*i+b]=v
 return M
for f in range(0,4):
 for k in range(0,4):
  for s in range(0,3):
   n=2*(f+k+s);d=2*f;r=d+k
   if n==0:continue
   for rep in range(2):
    B=J(n);V=eye(n)
    for t in range(3):V=mm(V,shear(n,(rep+t)%2))
    assert cg(B,V)==B
    vals=[F(2)**(2*rng.randrange(0,17)) for _ in range(f)]
    dd=[x for x in vals for i in range(2)];a0=dd+[v for _ in range(k)for v in(F(0),F(1))]+[F(0)]*(2*s)
    Vi=inv(V);A=mm(tr(Vi),mm(dg(a0),Vi));assert all(x.denominator==1 for row in A for x in row)
    I=piv(A);assert len(I)==r
    if r==0:assert A==z(n,n);S['zero_rank_cases']+=1;continue
    C=cols(A,I);W=rect(A,I,I);Wi=inv(W);assert pd(W)
    G=mm(tr(C),C);U=mm(inv(B),C);F0=mm(tr(C),U);assert tr(F0)==sc(-1,F0)
    assert mm(C,mm(Wi,tr(C)))==A and cg(B,U)==sc(-1,F0) and cg(A,U)==mm(tr(F0),mm(Wi,F0))
    S['short_factor_cells']+=n*n+2*r*r;eps=F(1,2**15)
    if k:
     T0=mm(Wi,mm(tr(C),cols(V,[d+2*i+1 for i in range(k)])))
     T=mm(T0,add(eye(k),[[eps*rng.randrange(-2,3)for _ in range(k)]for _ in range(k)]));assert mm(F0,T)==z(r,k) and near(cg(W,T))
     # Actual conjugation-fixed real zero bank (realify, perturb from imaginary copy, project).
     Tbig=T+[[eps*x for x in row]for row in T];Cr=dg([F(1)]*r+[F(-1)]*r)
     assert sc(F(1,2),add(Tbig,mm(Cr,Tbig)))==T+z(r,k);S['zero_real_projection_cells']+=2*r*k
     Y0=mm(C,mm(inv(G),mm(W,T)));X0=mm(U,T);Mi=cg(A,Y0);assert Mi==cg(W,T)
     assert mm(B,X0)==mm(A,Y0) and mm(A,X0)==z(n,k)
     C0=cg(B,Y0);Yi=sub(Y0,sc(F(1,2),mm(X0,mm(inv(Mi),C0))));Xi=mm(X0,inv(Mi));Ch=cat(Xi,Yi);Jc=Jbank(k)
     assert cg(B,Ch)==Jc and cg(A,Ch)==block(z(k,k),Mi) and near(Mi)
     assert mm(inv(B),mm(A,Yi))==mm(Xi,Mi)
     Pi=sub(eye(n),mm(Ch,mm(inv(Jc),mm(tr(Ch),B))))
     assert mm(B,Pi)==mm(tr(Pi),B) and mm(A,Pi)==mm(tr(Pi),A)
     S['literal_chain_projection_cells']+=2*n*n;S['chain_identity_cells']+=n*k*3
    else:Ch=z(n,0);Jc=[];Mi=[];Pi=eye(n);Y0=z(n,0);T=z(r,0)
    if d:
     Rt=[F(1,2**((x.numerator.bit_length()-1)//2))for x in dd];Q=dg([F(1),F(-1)]*f);O0=dg(Rt);La0=dg(dd)
     P=mm(Wi,mm(tr(C),mm(cols(V,list(range(d))),mm(O0,Q))))
     assert cg(W,P)==eye(d) and mm(F0,P)==mm(W,mm(P,mm(La0,J(d))))
     Mix=eye(d)
     for i in range(d):
      for j in range(d):Mix[i][j]+=eps*rng.randrange(-3,4)*min(F(1),dd[j]/dd[i])
     RY=mm(P,Mix)
     if k:RY=add(RY,mm(T,[[eps*rng.randrange(-3,4)for _ in range(d)]for _ in range(k)]))
     lam=[x*(1+eps*rng.randrange(-2,3))for x in vals for _ in(0,1)] # overwrite paired roots consistently
     lam=[lam[i//2*2]for i in range(d)];La=dg(lam)
     RZ=mm(Wi,mm(F0,mm(RY,inv(mm(La,J(d))))))
     assert mm(F0,RY)==mm(W,mm(RZ,mm(La,J(d)))) and near(cg(W,RY)) and near(cg(W,RZ))
     O=dg([t*(1+eps)for t in Rt]);Oi=inv(O);S0=mm(U,mm(RY,mm(O,Q)));K0=cg(B,S0)
     Mp=mm(tr(RY),mm(W,mm(RZ,mm(La,mm(O,O)))))
     assert K0==sc(-1,mm(Q,mm(O,mm(Mp,mm(Oi,mm(J(d),Q))))))
     assert mm(Oi,mm(K0,O))==sc(-1,mm(Q,mm(Mp,mm(J(d),Q))))
     assert mm(O,mm(K0,Oi))==sc(-1,mm(Q,mm(J(d),mm(tr(Mp),Q))))
     Dg=mm(La,mm(O,O));Ahat=mm(Q,mm(tr(J(d)),mm(Dg,mm(cg(W,RZ),mm(Dg,mm(J(d),Q))))))
     assert cg(A,mm(S0,O))==Ahat and near(Ahat)
     S1=mm(Pi,S0);assert cg(B,S1)==K0 and cg(A,S1)==cg(A,S0)
     if S1!=S0:S['nontrivial_chain_subtractions']+=1
     E=correct(K0,'finite_schur_cells');assert near_op(E) and near_op(mm(Oi,mm(E,O)))
     Sf=mm(S1,E);assert cg(B,Sf)==J(d) and near(cg(A,mm(Sf,O)))
     S['literal_grade_cells']+=4*d*d;S['relative_finite_cells']+=2*d*d
    else:Sf=z(n,0)
    # Exact complex-column equivalent real bank L, selected in pairs.
    BC=mm(B,C);Dfull=[]
    for i in range(r):Dfull.extend([i,r+i])
    Lall=cols(cat(C,BC),Dfull);I2=select_pairs(Lall,'col');L=cols(Lall,I2);e=len(I2)
    assert e==len(piv(Lall));assert pd(cg(eye(n),L));BL=cg(B,L)
    assert len(piv(BL))==e;GL=cg(eye(n),L);Kphys=cat(U,Y0);K=mm(inv(GL),mm(tr(L),Kphys));assert mm(L,K)==Kphys
    assert len(piv(K))==r+k
    M=mm(tr(K),mm(BL,K));P0=sub(eye(e),mm(K,mm(inv(M),mm(tr(K),BL))))
    h=e-r-k;assert len(piv(P0))==h;assert mm(P0,P0)==P0 and mm(BL,P0)==mm(tr(P0),BL)
    if h:
     for pp in [101,1009,10007,65537]:
      try:
       Pp=piv(P0,pp)
       if len(Pp)!=h:continue
       Z0=cols(P0,Pp);Kz=cg(BL,Z0)
       if len(piv(Kz,pp))==h:break
      except ValueError:continue
     else:raise AssertionError('no good modular basis')
     assert len(piv(Z0))==h and len(piv(Kz))==h
     while True:
      R=[[F(rng.randrange(pp))for _ in range(h)]for _ in range(h)];Kr=cg(Kz,R)
      if all(len(piv(rect(Kr,list(range(j)),list(range(j))),pp))==j for j in range(2,h+1,2)):break
     Zs=mm(L,mm(Z0,mm(R,correct(Kr,'inside_zero_schur_cells'))));assert cg(B,Zs)==J(h) and mm(A,Zs)==z(n,h)
     S['inner_zero_modular_cells']+=e*h+h*h;S['inner_zero_cases']+=1
    else:Zs=z(n,0)
    # Pair pivot row chart for E0^perp: the realfication of a complex Hermitian Gram.
    Rsel=select_pairs(L,'row');assert len(Rsel)==e
    Rrem=[i for i in range(n)if i not in Rsel];assert len(Rrem)==n-e
    if Rrem:
     L0=rect(L,Rsel,list(range(e)));L1=rect(L,Rrem,list(range(e)))
     Ztop=sc(-1,mm(inv(tr(L0)),tr(L1)));Zp=z(n,n-e)
     for i,row in zip(Rsel,Ztop):Zp[i]=row
     for i,row in zip(Rrem,eye(n-e)):Zp[i]=row
     assert mm(tr(L),Zp)==z(e,n-e) and mm(B,Zp)==mm(Zp,J(n-e))
     Zpgram=cg(B,Zp);assert Zpgram==mm(J(n-e),cg(eye(n),Zp))
     Zp=mm(Zp,correct(Zpgram,'outside_zero_schur_cells'));assert cg(B,Zp)==J(n-e) and mm(A,Zp)==z(n,n-e)
     S['outer_zero_cases']+=1;S['literal_complex_chart_cells']+=n*(n-e)
    else:Zp=z(n,0)
    Zall=cat(Zs,Zp);St=cat(cat(Sf,Ch),Zall);assert len(St[0])==n
    Jtot=block(block(J(d),Jc),J(n-d-2*k));assert cg(B,St)==Jtot
    At=cg(A,St);assert At==block(block(rect(At,list(range(d)),list(range(d))),block(z(k,k),Mi)),z(n-d-2*k,n-d-2*k))
    S['full_symplectic_cells']+=n*n;S['full_metric_cells']+=n*n;S['nonzero_rank_cases']+=1
print(json.dumps(dict(sorted(S.items())),indent=2))
