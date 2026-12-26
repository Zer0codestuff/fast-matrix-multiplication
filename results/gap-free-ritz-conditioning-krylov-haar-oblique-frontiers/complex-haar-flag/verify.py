#!/usr/bin/env python3
from fractions import Fraction as F
import random, json
rng=random.Random(9261713);counts={}
def ck(k,b,n=1):assert b,k;counts[k]=counts.get(k,0)+n
class Z:
 __slots__=('a','b')
 def __init__(self,a=0,b=0):
  if isinstance(a,Z):self.a,self.b=a.a,a.b
  else:self.a,self.b=F(a),F(b)
 def __add__(x,y):
  y=Z(y);return Z(x.a+y.a,x.b+y.b)
 __radd__=__add__
 def __neg__(x):return Z(-x.a,-x.b)
 def __sub__(x,y):return x+-Z(y)
 def __rsub__(x,y):return Z(y)+-x
 def __mul__(x,y):
  y=Z(y);return Z(x.a*y.a-x.b*y.b,x.a*y.b+x.b*y.a)
 __rmul__=__mul__
 def __truediv__(x,y):
  y=Z(y);u=x*y.conj();d=y.abs2();return Z(u.a/d,u.b/d)
 def __rtruediv__(x,y):return Z(y)/x
 def __pow__(x,n):
  if n<0:return (1/x)**(-n)
  if n==0:return Z(1)
  y=x**(n//2);return y*y*(x if n%2 else 1)
 def conj(x):return Z(x.a,-x.b)
 def abs2(x):return x.a*x.a+x.b*x.b
 def __eq__(x,y):
  y=Z(y);return x.a==y.a and x.b==y.b
 def __bool__(x):return bool(x.a or x.b)
def mat(n,m,fn):return [[Z(fn(i,j))for j in range(m)] for i in range(n)]
def eye(n):return mat(n,n,lambda i,j:int(i==j))
def adj(A):return [[v.conj()for v in c]for c in zip(*A)]
def mul(A,B):return [[sum(x*y for x,y in zip(row,col))for col in zip(*B)]for row in A]
def mv(A,x):return [sum(a*b for a,b in zip(row,x))for row in A]
def sub(A,B):return [[a-b for a,b in zip(x,y)]for x,y in zip(A,B)]
def scale(A,a):return [[x*a for x in row]for row in A]
def solve(A,B):
 n=len(A);m=len(B[0]);H=[row[:]+b[:] for row,b in zip(A,B)]
 for i in range(n):
  p=next(j for j in range(i,n)if H[j][i]);H[i],H[p]=H[p],H[i];q=H[i][i];H[i]=[x/q for x in H[i]]
  for j in range(n):
   if j!=i:
    q=H[j][i];H[j]=[a-q*b for a,b in zip(H[j],H[i])]
 return [row[n:n+m]for row in H]
def det(A):
 n=len(A);H=[row[:]for row in A];D=Z(1)
 for i in range(n):
  p=next((j for j in range(i,n)if H[j][i]),None)
  if p is None:return Z(0)
  if p!=i:H[i],H[p]=H[p],H[i];D=-D
  q=H[i][i];D*=q
  for j in range(i+1,n):
   t=H[j][i]/q
   for l in range(i+1,n):H[j][l]-=t*H[i][l]
   H[j][i]=Z()
 return D

def diag(d):return mat(len(d),len(d),lambda i,j:d[i]if i==j else 0)
def dot(x,y):return sum(a.conj()*b for a,b in zip(x,y))
def norm2(x):return sum(v.abs2()for v in x)
def fnorm2(X):return sum(norm2(row)for row in X)
def col(X,j):return [row[j]for row in X]
def vsub(x,y):return [a-b for a,b in zip(x,y)]
def vscale(x,a):return [v*a for v in x]
def pval(a,z):return sum(c*z**j for j,c in enumerate(a))
def prod(a):
 c=Z(1)
 for x in a:c*=x
 return c
def inv(A):return solve(A,eye(len(A)))
def pc(A,G,z,i=None,j=None,phase=Z(1),t=Z()):
 n=len(G);R=[row[:]for row in G];L=adj(G)
 if i is not None:R[i][j]+=phase*t;L[j][i]+=phase.conj()*t
 return det(mul(L,mul(sub(scale(eye(n),z),A),R)))
def tcoef(A,G,z,i,j,phase):
 f=pc(A,G,z);p=pc(A,G,z,i,j,phase,Z(1));m=pc(A,G,z,i,j,phase,Z(-1));return [f,(p-m)/2,(p+m)/2-f]
def pplus(a,b):return [(a[i]if i<len(a)else Z())+(b[i]if i<len(b)else Z())for i in range(max(len(a),len(b)))]
def pscale(a,x):return [v*x for v in a]
def pmul(a,b):
 c=[Z()for _ in range(len(a)+len(b)-1)]
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 return c
def ppow(a,n):
 p=[Z(1)]
 for _ in range(n):p=pmul(p,a)
 return p
def degree(a):return max((i for i,c in enumerate(a)if c),default=-1)
def discriminant(c):
 if len(c)==3:
  d,b,a=c;return pplus(ppow(b,2),pscale(pmul(a,d),-4))
 if len(c)==4:
  d,c0,b,a=c
  terms=[pmul(ppow(b,2),ppow(c0,2)),pscale(pmul(a,ppow(c0,3)),-4),pscale(pmul(ppow(b,3),d),-4),pscale(pmul(ppow(a,2),ppow(d,2)),-27),pscale(pmul(pmul(a,b),pmul(c0,d)),18)]
  p=[Z()]
  for t in terms:p=pplus(p,t)
  return p
 raise ValueError('degree')
def gcase(A,G,roots,R,L,S,labels,stress=False):
 n=len(G);k=len(G[0]);M=mul(adj(G),G);dm=det(M);B=mul(adj(G),mul(A,G))
 ck('exact_input_diagonalizer',mul(A,S)==mul(S,diag(labels)),n*n)
 ck('physical_gram_full_rank',dm.b==0 and dm.a>0)
 for z in [Z(j,F(j%3,7))for j in range(k+1)]+roots:
  ck('actual_generalized_characteristic',pc(A,G,z)==dm*prod(z-l for l in roots))
 KF2=fnorm2(S)*fnorm2(inv(S));GF2=fnorm2(G)
 for j0,lmb in enumerate(roots):
  r=col(R,j0);ell=col(L,j0);b=mv(inv(M),mv(adj(G),r));a=mv(inv(M),mv(adj(G),ell))
  ck('physical_preimages',mv(G,b)==r and mv(G,a)==ell,2*n)
  u=vsub(mv(A,r),vscale(r,lmb));v=vsub(mv(adj(A),ell),vscale(ell,lmb.conj()));D=dot(ell,r);c2=norm2(r)*norm2(ell)/D.abs2()
  ck('actual_both_residual_projected_zero',all(x==0 for x in mv(adj(G),u)+mv(adj(G),v)),2*k)
  ck('actual_generalized_right_left',mv(B,b)==vscale(mv(M,b),lmb) and mv(adj(B),a)==vscale(mv(M,a),lmb.conj()),2*k)
  d2=min((lmb-z).abs2()for z in labels);ck('actual_off_input_simple_root',d2>0 and D!=0)
  fz=dm*prod(lmb-z for j,z in enumerate(roots)if j!=j0);ck('simple_nonzero_derivative',fz!=0)
  total=0
  for i in range(n):
   for j in range(k):
    ax=a[j].conj()*u[i];by=v[i].conj()*b[j];dx=(ax+by)/D;dy=Z(0,1)*(by-ax)/D
    for phase,predict in [(Z(1),dx),(Z(0,1),dy)]:
     tc=tcoef(A,G,lmb,i,j,phase)
     ck('exact_implicit_parameter_derivative',-tc[1]/fz==predict)
     ck('actual_complexified_quadratic',pc(A,G,lmb,i,j,phase,Z(1,2))==pval(tc,Z(1,2)))
     total+=predict.abs2()
    ck('exact_entry_parallelogram',D.abs2()*(dx.abs2()+dy.abs2())==2*(ax.abs2()+by.abs2()))
  ck('full_physical_gradient_identity',total*D.abs2()==2*(norm2(a)*norm2(u)+norm2(b)*norm2(v)))
  ck('actual_gap_free_condition_gradient_lower',total*KF2*GF2>=4*c2*d2)
  ck('physical_diagonalization_residual_guards',norm2(u)*KF2>=norm2(r)*d2 and norm2(v)*KF2>=norm2(ell)*d2,2)
  if stress:ck('actual_severe_nonnormal_compression',c2>=F(1,1)/(roots[0]-roots[1]).abs2())
 # Recover t-quadratic coefficients of the complete z polynomial at a real
 # and imaginary coordinate; independently evaluate on other z,t pairs.
 for i,j,phase in ((0,0,Z(1)),(n-1,k-1,Z(0,1))):
  zs=[Z(z)for z in range(k+1)];V=mat(k+1,k+1,lambda h,l:zs[h]**l);coeff=solve(V,[tcoef(A,G,z,i,j,phase)for z in zs]);
  ck('actual_t_degree_at_most_two',all(degree(row)<=2 for row in coeff),k+1)
  dd=discriminant(coeff);ck('actual_discriminant_degree_bound',degree(dd)<=4*k-4 and degree(dd)>=0)
  for t in (Z(-2),Z(2,1),Z(F(1,7),F(2,3))):
   cc=[pval(row,t)for row in coeff];ct=discriminant([[z]for z in cc]);ck('literal_discriminant_specialization',pval(dd,t)==ct[0]);
   for z in (Z(3,2),Z(-2,F(1,5)),Z(F(7,11))):ck('actual_bivariate_polynomial',pc(A,G,z,i,j,phase,t)==pval(cc,z))
  for z in labels:
   p=[sum(coeff[q][j]*z**q for q in range(k+1))for j in range(3)];ck('input_label_forbidden_polynomial_degree',degree(p)<=2 and degree(p)>=0)
# Normal complex diagonal matrices with a 6-by-2 rational Parseval frame.
# We prescribe a truly nonnormal 2-by-2 Ritz matrix [lambda1, h; 0,lambda2].
# At tiny separation it is arbitrarily poorly conditioned for this one
# deterministic frame (which has tiny Gaussian-neighborhood probability).
for shift in range(10):
 n=6;k=2;a=F(3,5);b=F(2,5);h=Z(1);delta=F(1,2**(3*shift+1));l0=Z(F(shift+1,7),F(2,9));l1=l0+delta;Q=[[Z(a),Z()],[Z(),Z(a)],[Z(b),Z(b)],[Z(b),Z(-b)],[Z(b),Z(0,b)],[Z(b),Z(0,-b)]]
 z4=Z(10+shift,2);z3=z4+h/(2*b*b);z6=Z(-7,11+shift);z5=z6-Z(0,1)*h/(2*b*b);base=b*b*(z3+z4+z5+z6);labels=[(l0-base)/(a*a),(l1-base)/(a*a),z3,z4,z5,z6];A=diag(labels);ck('exact_parseval_frame',mul(adj(Q),Q)==eye(2),4)
 ck('literal_highly_nonnormal_normal_compression',mul(adj(Q),mul(A,Q))==[[l0,h],[Z(),l1]],4)
 ck('actual_spectrum_distinct',all(labels[i]!=labels[j]for i in range(n)for j in range(i)))
 T=[[Z(1),h/delta],[Z(),Z(1)]];M0=[[Z(2,shift%3),Z(1,1)],[Z(),Z(3,1)]];G=mul(Q,M0);R=mul(Q,T);L=mul(Q,adj(inv(T)));gcase(A,G,[l0,l1],R,L,eye(n),labels,True)
# Dense nonnormal diagonalizable input, exact selected Ritz roots, and
# nonorthogonal preimage banks with physical left/right vector norms.
for k in (2,3):
 for rep in range(7):
  n=2*k;lam=[Z(F(i+1,5),F(rep+i,7))for i in range(k)];xi=[Z(10+i,rep)for i in range(k)];eta=[Z(-8-i,-rep-i)for i in range(k)];labels=xi+eta;A0=mat(n,n,lambda i,j:0);S0=mat(n,n,lambda i,j:0)
  for j in range(k):
   l=lam[j];x=xi[j];y=eta[j];mu=x+y-l;A0[j][j]=l;A0[j][k+j]=Z(1);A0[k+j][j]=l*mu-x*y;A0[k+j][k+j]=mu
   S0[j][j]=S0[j][k+j]=Z(1);S0[k+j][j]=x-l;S0[k+j][k+j]=y-l
  P=eye(n);T=eye(k)
  for i in range(k):
   for j in range(i+1,k):T[i][j]=P[i][j]=Z(rng.randrange(-3,4),rng.randrange(-3,4))
  a=[Z(rng.randrange(1,5))for _ in range(n)];U=sub(eye(n),mat(n,n,lambda i,j:2*a[i]*a[j]/dot(a,a)));ck('literal_householder',mul(adj(U),U)==eye(n),n*n)
  S=mul(U,mul(P,S0));A=mul(S,mul(diag(labels),inv(S)));Q=mat(n,k,lambda i,j:U[i][j]);R=mul(Q,T);L=mul(Q,adj(inv(T)));W=mat(k,k,lambda i,j:Z(3+i,1)if i==j else Z(rng.randrange(-2,3),1)if j>i else 0);G=mul(Q,W)
  ck('actual_rotated_compression',mul(adj(Q),mul(A,Q))==mul(T,mul(diag(lam),inv(T))),k*k)
  gcase(A,G,lam,R,L,S,labels)
# Literal repeated label limits using an unchanged dense diagonalization S and
# actual rectangular physical pencil, verify exact affine coefficient path.
for n in (3,5,7):
 k=n-1;S=eye(n)
 for i in range(n):
  for j in range(i+1,n):S[i][j]=Z(rng.randrange(-4,5),rng.randrange(-4,5))
 G=mat(n,k,lambda i,j:Z(rng.randrange(-3,4),rng.randrange(-3,4))+Z(4*int(i==j)))
 if not det(mul(adj(G),G)):continue
 labels=[Z(i//2,F(i//2,3))for i in range(n)];dirs=[Z(i+1)for i in range(n)];A=mul(S,mul(diag(labels),inv(S)));F0=mul(adj(G),mul(A,G));M=mul(adj(G),G);C=mul(adj(G),mul(S,mul(diag(dirs),mul(inv(S),G))))
 for t in (F(1,2**8),F(1,2**48),F(1,2**160)):
  z=[x+t*y for x,y in zip(labels,dirs)];At=mul(S,mul(diag(z),inv(S)));ck('literal_simple_spectrum_approximation',all(z[i]!=z[j]for i in range(n)for j in range(i)));ck('exact_repeated_label_limit_pencil',sub(mul(adj(G),mul(At,G)),F0)==scale(C,t),k*k)
# Probability and local Bloch constants: exact rational ledger (analytic
# Schwarz/Rouche and Gaussian density estimates are proved, not sampled).
for n in range(2,80):
 S=sum(2*n*k*(k+n)for k in range(1,n));ck('full_flag_tail_budget',S<=2*n**4)
 for k in range(1,n):ck('forbidden_root_degree_ledger',2+max(0,4*k-4)+2*n<=4*(k+n))
for m in range(1,50):
 d=F(1,3*m);S=F(m*m+7);T=8*S/d;R2=128*S*S/(d*d)
 ck('weak_L1_truncation_union_bound',S/T<=d/8);ck('weak_L1_squared_markov_bound',2*S*T/R2<=d/8)
ck('exact_rouche_constant_slack',F(3,8)*F(1,8)+F(1,16)<F(1,8))
print(json.dumps(dict(sorted(counts.items())),sort_keys=True,separators=(',',':')))
