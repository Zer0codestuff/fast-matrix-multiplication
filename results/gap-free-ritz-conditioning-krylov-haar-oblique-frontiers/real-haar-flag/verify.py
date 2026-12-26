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

def re(A):return all(x.b==0 for row in A for x in row)
def madd(A,B):return [[a+b for a,b in zip(x,y)]for x,y in zip(A,B)]
def outer(x,y):return [[a*b for b in y]for a in x]
def tr(A):return sum(A[i][i]for i in range(len(A)))
def conjv(x):return [z.conj()for z in x]
def gcase(A,Q,W,roots,labels,S,stress=False):
 n=len(A);k=len(Q[0]);G=mul(Q,W);M=mul(adj(G),G);Mdet=det(M);H=mul(adj(Q),mul(A,Q));ck('literal_real_bank',re(A) and re(Q)and re(W))
 ck('known_exact_physical_white_frame',mul(adj(Q),Q)==eye(k),k*k);ck('exact_input_diagonalizer',mul(A,S)==mul(S,diag(labels)),n*n)
 KF2=fnorm2(S)*fnorm2(inv(S));GF2=fnorm2(G)
 for lmb in roots:
  # This test uses the actual 2-by-2 projected matrix with nonzero H12.
  x=[H[0][1],lmb-H[0][0]];y=[lmb.conj()-H[1][1],H[0][1]]
  ck('right_adjoint_exact_pair',mv(H,x)==vscale(x,lmb) and mv(adj(H),y)==vscale(y,lmb.conj()),4)
  r=mv(Q,x);ell=mv(Q,y);b=mv(inv(W),x);a=mv(inv(W),y);u=vsub(mv(A,r),vscale(r,lmb));v=vsub(mv(adj(A),ell),vscale(ell,lmb.conj()));D=dot(ell,r);c2=norm2(x)*norm2(y)/D.abs2();d2=min((lmb-z).abs2()for z in labels)
  ck('physical_preimages_and_norm',mv(G,b)==r and mv(G,a)==ell and dot(y,x)==D and norm2(x)==norm2(r)and norm2(y)==norm2(ell),2*n+3)
  ck('both_projected_residual_zero',all(z==0 for z in mv(adj(G),u)+mv(adj(G),v)),2*k)
  ck('off_input_simple_root',d2>0 and D!=0)
  fz=Mdet*prod(lmb-z for z in roots if z!=lmb);grad=mat(n,k,lambda i,j:0)
  for i in range(n):
   for j in range(k):
    g=(u[i]*a[j].conj()+v[i].conj()*b[j])/D;grad[i][j]=g;tc=tcoef(A,G,lmb,i,j,Z(1));ck('literal_real_entry_derivative',-tc[1]/fz==g);ck('literal_real_complexified_quadratic',pc(A,G,lmb,i,j,Z(1),Z(2,1))==pval(tc,Z(2,1)))
  Zwhite=scale(mul(grad,adj(W)),D);sumouter=madd(outer(u,conjv(y)),outer(conjv(v),x));ck('exact_whitened_real_gradient',Zwhite==sumouter,n*k)
  xy=sum(a*b for a,b in zip(x,y));cross=dot(u,conjv(v))*xy;nom=norm2(u)*norm2(y)+norm2(v)*norm2(x);ck('exact_cross_gradient_identity',fnorm2(Zwhite)==nom+2*cross.a)
  if lmb.b:
   ck('nonreal_conjugate_bilinear_orthogonality',xy==0 and fnorm2(Zwhite)==nom,2)
  else:
   ck('real_pair_actual_cross_norm',all(z.b==0 for z in x+y)and xy.abs2()==D.abs2())
  if c2>=4:
   ck('large_condition_mixed_term_guard',fnorm2(Zwhite)*2>=nom)
   ck('actual_real_gradient_relative_condition_bound',fnorm2(grad)*GF2*KF2>=c2*d2)
  if stress:ck('actual_condition_stress',c2>=F(1,1)/(roots[0]-roots[1]).abs2())
  ck('physical_residual_distance_guard',norm2(u)*KF2>=d2*norm2(r) and norm2(v)*KF2>=d2*norm2(ell),2)
# Real normal 6-by-6 A, known rational orthonormal 6-by-2 frame, both real
# and nonreal severe-condition compressed eigenvalues. The last 2x2 block
# is a genuine rotation/scaling (complex conjugate eigenlabels).
for rep in range(10):
 for mode in ('real','nonreal'):
  d=F(1,2**(3*rep+1));a0=Z(-7);z4=Z(10+rep);Q=[[Z(F(1,2)),Z()],[Z(),Z(F(1,2))],[Z(F(1,2)),Z(F(1,2))],[Z(F(1,2)),Z(-F(1,2))],[Z(F(1,2)),Z()],[Z(),Z(F(1,2))]]
  if mode=='real':alpha=Z(d);beta=Z();g=Z();roots=[alpha,beta]
  else:alpha=Z(d);beta=Z(-d);g=Z(-2*d*d);roots=[Z(0,d),Z(0,-d)]
  h=Z(1);z3=z4+2*(h+g);b0=2*(g-h);z1=4*alpha-z3-z4-a0;z2=4*beta-z3-z4-a0;A=diag([z1,z2,z3,z4,a0,a0]);A[4][5]=-b0;A[5][4]=b0;labels=[z1,z2,z3,z4,a0+Z(0,1)*b0,a0-Z(0,1)*b0];S=eye(6);S[4][5]=Z(1);S[5][4]=Z(0,-1);S[5][5]=Z(0,1)
  ck('actual_real_normality',mul(A,adj(A))==mul(adj(A),A),36);ck('literal_target_real_compression',mul(adj(Q),mul(A,Q))==[[alpha,h],[g,beta]],4)
  W=[[Z(2),Z(rep%3-1)],[Z(),Z(3)]];gcase(A,Q,W,roots,labels,S,True)
# Arbitrary real diagonalizable A including physically nonnormal complex
# compressed roots despite all INPUT labels real. Exact dense similarity.
for rep in range(12):
 d=F(1,2**(rep+2));alpha=Z(F(rep,7)+d);beta=Z(F(rep,7)-d);h=Z(1);g=Z(-2*d*d);C=[[alpha,h],[g,beta]];X=[Z(5+rep),Z(9+rep)];Y=[Z(-5-rep),Z(-9-rep)];labels=X+Y;S0=mat(4,4,lambda i,j:int(i==j%2)if i<2 else ((X[j%2]if j<2 else Y[j%2])*int(i%2==j%2)-C[i%2][j%2]));A0=mul(S0,mul(diag(labels),inv(S0)));ck('literal_prescribed_top_action',[[A0[i][j]for j in range(2)]for i in range(2)]==C,4)
 a=[Z(rng.randrange(1,8))for _ in range(4)];U=sub(eye(4),mat(4,4,lambda i,j:2*a[i]*a[j]/dot(a,a)));S=mul(U,S0);A=mul(S,mul(diag(labels),inv(S)));Q=[[U[i][j]for j in range(2)]for i in range(4)];W=[[Z(3),Z(rep%5)],[Z(),Z(2)]];gcase(A,Q,W,[Z(F(rep,7),d),Z(F(rep,7),-d)],labels,S,True)
# Orthogonal projection of an invariant conjugate plane along a nonorthogonal
# invariant sum W. Verify the actual projected action, similar trace and two
# real Rayleigh quotients realizing an exclusion witness.
for n in (4,6,8):
 for rep in range(5):
  B=mat(n,n,lambda i,j:0);labels=[]
  for j in range(0,n,2):
   a=Z(j+2);b=Z(j+3);B[j][j]=B[j+1][j+1]=a;B[j][j+1]=-b;B[j+1][j]=b;labels += [a+Z(0,1)*b,a-Z(0,1)*b]
  S=eye(n)
  for i in range(n):
   for j in range(i+1,n):S[i][j]=Z(rng.randrange(-3,4))
  A=mul(S,mul(B,inv(S)));W=[[S[i][j]for j in range(n-2)]for i in range(n)];E=[[S[i][j]for j in range(n-2,n)]for i in range(n)];P=sub(eye(n),mul(W,mul(inv(mul(adj(W),W)),adj(W))));V=mul(P,E)
  ck('literal_invariant_sum_projection',mul(adj(W),V)==mat(n-2,2,lambda i,j:0),2*(n-2))
  ck('actual_projected_plane_similarity',mul(P,mul(A,V))==mul(V,[[B[i][j]for j in range(n-2,n)]for i in range(n-2,n)]),2*n)
  x=col(V,0);y=vsub(col(V,1),vscale(x,dot(x,col(V,1))/dot(x,x)));ck('exact_projected_orthogonal_pair',dot(x,y)==0 and dot(x,x)!=0 and dot(y,y)!=0)
  a=dot(x,mv(A,x))/dot(x,x);b=dot(y,mv(A,y))/dot(y,y);target=Z(n-2+2+1);ck('trace_rayleigh_average_and_exclusion',(a+b)/2==B[-1][-1] and (a!=target or b!=target))
  for h,ray in ((x,a),(y,b)):
   U=[row+[h[i]]for i,row in enumerate(W)];M=mul(adj(U),U)
   for z in (Z(0),Z(1,2),Z(-5,3)):
    ck('literal_odd_dimension_schur_scalar',pc(A,U,z)==det(M)*(z-ray)*prod(z-l for l in labels[:-2]))
# Condition-preserving real spectral metric: nonconjugate mixed bases for
# repeated complex eigenspaces and nonreal coordinates for real eigenspaces.
for rep in range(9):
 n=6;C=diag([Z(2),Z(2),Z(-1),Z(-1),Z(-1),Z(-1)])
 for j in (2,4):C[j][j+1]=Z(-3);C[j+1][j]=Z(3)
 L=eye(n)
 for i in range(n):
  for j in range(i+1,n):L[i][j]=Z(rng.randrange(-4,5))
 T0=eye(n)
 for j in (2,4):T0[j][j+1]=Z(1);T0[j+1][j]=Z(0,-1);T0[j+1][j+1]=Z(0,1)
 labels=[Z(2),Z(2),Z(-1,3),Z(-1,-3),Z(-1,3),Z(-1,-3)];A=mul(L,mul(C,inv(L)));T0=mul(L,T0);V=eye(n);V[0][1]=Z(rep+1,2);V[2][4]=Z(2,rep+1);V[3][5]=Z(-3,1);S=mul(T0,V);ck('nonconjugate_repeated_eigenbasis',mul(A,S)==mul(S,diag(labels)),n*n)
 Si=inv(S);W=mul(adj(Si),Si);W0=mat(n,n,lambda i,j:W[i][j].a);ck('real_symmetrized_positive_metric',re(W0)and W0==adj(W0),n*n)
 for k in range(1,n+1):
  p=det([r[:k]for r in W0[:k]]);ck('exact_positive_metric_principal_minor',p.b==0 and p.a>0)
 G=mul(adj(T0),mul(W0,T0));
 for i in range(n):
  for j in range(n):
   if labels[i]!=labels[j]:ck('all_distinct_eigenspaces_metric_orthogonal',G[i][j]==0)
 ck('conjugate_metrics_exact',G[2][2]==G[3][3] and G[4][4]==G[5][5] and G[2][4].conj()==G[3][5],3)
# Exact tiny real approximation retaining conjugate pairs and avoiding Re-label
# collision, including purely skew-symmetric structural zero.
for rep in range(12):
 t=F(1,2**(rep+10));base=[Z(),Z(0,2),Z(0,-2),Z(0,3),Z(0,-3)];labels=[Z(t),Z(2*t,2),Z(2*t,-2),Z(3*t,3),Z(3*t,-3)];A0=diag([Z()for _ in range(5)]);A0[1][2]=Z(-2);A0[2][1]=Z(2);A0[3][4]=Z(-3);A0[4][3]=Z(3)
 A=madd(A0,diag([Z(t),Z(2*t),Z(2*t),Z(3*t),Z(3*t)]));ck('real_structural_label_perturbation',re(A)and labels[1].conj()==labels[2]and labels[3].conj()==labels[4] and labels[1].a!=labels[0].a and labels[3].a!=labels[0].a)
 for z in (Z(1,2),Z(-3,5)):
  ck('actual_simple_approximation_spectrum',det(sub(scale(eye(5),z),A))==prod(z-l for l in labels))
print(json.dumps(dict(sorted(counts.items())),sort_keys=True,separators=(',',':')))
