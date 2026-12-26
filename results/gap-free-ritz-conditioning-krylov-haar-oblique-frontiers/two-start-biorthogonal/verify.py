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

def tp(A):return [list(c)for c in zip(*A)]
def conj(A):return [[x.conj()for x in r]for r in A]
def conjv(x):return [v.conj()for v in x]
def tr(A):return sum(A[i][i]for i in range(len(A)))
def re(A):return all(x.b==0 for r in A for x in r)
def madd(A,B):return [[a+b for a,b in zip(x,y)]for x,y in zip(A,B)]
def vsub(x,y):return [a-b for a,b in zip(x,y)]
def vscale(x,a):return [v*a for v in x]
def outer(x,y):return [[a*b for b in y]for a in x]
def gramproj(W):return mul(W,mul(inv(mul(adj(W),W)),adj(W)))
def bil(x,y):return sum(a*b for a,b in zip(x,y))
def bank(B,V):return mul(B,V)
def moment(V,weights):return mul(tp(V),mul(diag(weights),V))
def polyF(V,zs,weights,z):return det(moment(V,[w*(z-a)for w,a in zip(weights,zs)]))
def polynomial_root_pair(zs,roots):
 return [1/(prod(z-a for j,a in enumerate(zs)if i!=j)*prod(z-r for r in roots))for i,z in enumerate(zs)]
def check_cov(beta,bs,ga,real=False,pairs=None):
 # Exact realification rows after removing common sqrt(2) except lone real
 # labels (which use ordinary real scalar). Every block row is orthonormal.
 for i,b in enumerate(beta):
  if real and pairs[i]==i:
   rows=[[Z(x.a/bs[i])for x in b]];ck('actual_real_block_covariance_map',re(rows) and mul(rows,adj(rows))==eye(1));continue
  if real and pairs[i]<i:continue
  rr=[Z(x.a/bs[i])for x in b]+[Z(x.b/bs[i])for x in b];ii=[Z(x.b/bs[i])for x in b]+[Z(-x.a/bs[i])for x in b];rows=[rr,ii];ck('literal_two_real_covariance_rows',mul(rows,adj(rows))==eye(2),4)
  gam=[Z(x.a)for x in ga[i]]+[Z(x.b)for x in ga[i]];w=dot(ga[i],b)/bs[i];ck('literal_grouped_realification_map',mv(rows,gam)==[Z(w.a),Z(w.b)],2)
def check_case(zs,roots,ms,real,pairs,rep):
 s=len(zs);k=len(roots);weights=polynomial_root_pair(zs,roots);n=sum(ms);beta=[];ga=[];bs=[];scaleq=[]
 for i in range(s):
  j=pairs[i]if real else i
  if real and j<i:
   beta.append(conjv(beta[j]));ga.append(conjv(ga[j]));bs.append(bs[j]);scaleq.append(scaleq[j]);ck('exact_conjugate_grouped_weight',weights[i]==weights[j].conj());continue
  q=1+(i+rep)%3;bsize=q*q;v=[Z()for _ in range(ms[i])];isr=real and j==i
  if len(v)==1:v[0]=Z(bsize)
  else:v[0]=Z(F(3*bsize,5));v[1]=Z(F(4*bsize,5))if isr else Z(0,F(4*bsize,5))
  g=vscale(v,weights[i].conj()/(bsize*bsize))
  if len(v)>1:
   # Add exact component perpendicular to beta (independent left group data).
   z=[Z()for _ in v];z[0]=Z(F(4*bsize,5));z[1]=-v[0].conj()*z[0]/v[1].conj();g=[a+b for a,b in zip(g,z)];ck('literal_perpendicular_left_component',dot(z,v)==0)
  beta.append(v);ga.append(g);bs.append(F(bsize));scaleq.append(q)
  ck('exact_group_norm',norm2(v)==bsize*bsize);ck('exact_group_paired_weight',dot(g,v)==weights[i])
 # Build dense input eigenbasis, real with explicit conjugate pairing when
 # needed, and arbitrary nonnormal complex otherwise.
 ix=[];start=0
 for m in ms:ix.append(list(range(start,start+m)));start+=m
 if real:
  S0=mat(n,n,lambda i,j:0);p=0
  for i in range(s):
   j=pairs[i]
   if j<i:continue
   if i==j:
    for a in ix[i]:S0[p][a]=Z(1);p+=1
   else:
    for a,b in zip(ix[i],ix[j]):S0[p][a]=S0[p][b]=Z(1);S0[p+1][a]=Z(0,1);S0[p+1][b]=Z(0,-1);p+=2
  ck('literal_conjugation_compatible_basis_dimension',p==n)
 else:S0=eye(n)
 S1=eye(n)
 for i in range(n):
  for j in range(i+1,min(n,i+3)):S1[i][j]=Z(rng.randrange(-2,3),0 if real else rng.randrange(-2,3))
 S=mul(S1,S0);Si=inv(S);Dfull=diag([zs[i]for i in range(s)for _ in ix[i]]);A=mul(S,mul(Dfull,Si));ck('literal_real_input_if_required',not real or re(A));ck('actual_exact_input_diagonalizer',mul(A,S)==mul(S,Dfull),n*n)
 Bb=mat(n,s,lambda i,j:0);Bg=mat(n,s,lambda i,j:0)
 for i in range(s):
  for j,a in enumerate(ix[i]):Bb[a][i]=beta[i][j];Bg[a][i]=ga[i][j]
 V=mat(s,k,lambda i,j:zs[i]**j);W=mul(S,mul(Bb,V));L=mul(adj(Si),mul(Bg,conj(V)));M=mul(adj(L),W);N=mul(adj(L),mul(A,W));M0=moment(V,weights);N0=moment(V,[x*z for x,z in zip(weights,zs)]);ck('actual_grouped_symmetric_moments',M==M0 and N==N0 and M==tp(M)and N==tp(N),4*k*k)
 ck('no_breakdown_exact',det(M)!=0)
 check_cov(beta,bs,ga,real,pairs)
 # Actual global b,c and Krylov recurrences, not abstract moments only.
 bp=mv(S,[x for b in beta for x in b]);cp=mv(adj(Si),[x for g in ga for x in g]);ck('actual_start_vectors_real_if_required',not real or all(x.b==0 for x in bp+cp))
 for j in range(k):
  ck('literal_right_left_krylov_bank',col(W,j)==bp and col(L,j)==cp,2*n);bp=mv(A,bp);cp=mv(adj(A),cp)
 for z in [Z(j,F(j%3,5))for j in range(k+1)]+roots:ck('actual_biorthogonal_characteristic',polyF(V,zs,weights,z)==det(M)*prod(z-l for l in roots))
 PW=gramproj(W);PL=gramproj(L);Mi=inv(M);K2=fnorm2(S)*fnorm2(Si);Bmax=max(bs);bmin=min(bs);G2=max(norm2(g)for g in ga)
 for idx,lmb in enumerate(roots):
  # Coefficient row of p(z)/(z-lambda): actual right eigenvector of M^-1 N.
  v=[Z(1)]
  for j,l in enumerate(roots):
   if j!=idx:v=pmul(v,[-l,Z(1)])
  ck('actual_symmetric_pencil_eigenvector',mv(N,v)==vscale(mv(M,v),lmb),k);D=bil(v,mv(M,v));ck('simple_bilinear_pair_nonzero',D!=0)
  r=mv(W,v);ell=mv(PW,mv(L,conjv(v)));rl=mv(L,conjv(v));ll=mv(PL,r);ck('actual_physical_pairings',dot(ell,r)==D and dot(ll,rl)==D.conj(),2)
  c2=norm2(r)*norm2(ell)/D.abs2();cd2=norm2(rl)*norm2(ll)/D.abs2();p=mv(V,v);bmass=sum(bs[i]*p[i].abs2()for i in range(s));bound=K2*G2*Bmax/bmin*bmass*bmass/D.abs2()
  ck('actual_right_left_physical_projector_bound',c2<=bound and cd2<=bound,2)
  d2=min((z-lmb).abs2()for z in zs);fz=det(M)*prod(lmb-z for j,z in enumerate(roots)if j!=idx);ders=[]
  for i in range(s):
   di=bs[i]*(zs[i]-lmb)*p[i]**2/D;ders.append(di);ww=weights[:];ww[i]+=bs[i];pp=polyF(V,zs,ww,lmb);ww[i]-=2*bs[i];mm=polyF(V,zs,ww,lmb);ck('exact_same_polynomial_square_derivative',-(pp-mm)/(2*fz)==di)
  total=0
  if real:
   for i in range(s):
    j=pairs[i]
    if i==j:total+=ders[i].abs2();continue
    if i>j:continue
    dr=ders[i]+ders[j];di=Z(0,1)*(ders[i]-ders[j]);ck('real_pair_exact_parallelogram',dr.abs2()+di.abs2()==2*(ders[i].abs2()+ders[j].abs2()));total+=(dr.abs2()+di.abs2())/2
    for phase,pred in [(Z(1),dr),(Z(0,1),di)]:
     # actual real direction modifies both conjugate weights, degree<=2.
     ww=weights[:];ww[i]+=phase*bs[i];ww[j]+=phase.conj()*bs[j];pp=polyF(V,zs,ww,lmb);ww[i]-=2*phase*bs[i];ww[j]-=2*phase.conj()*bs[j];mm=polyF(V,zs,ww,lmb);ck('literal_real_pair_implicit_derivative',-(pp-mm)/(2*fz)==pred)
  else:total=sum((a.abs2()+(Z(0,1)*a).abs2())/2 for a in ders)
  ck('actual_realified_gradient_exact',total==sum(a.abs2()for a in ders));ck('physical_gap_free_gradient_transfer',total*K2*G2*Bmax/bmin*s>=d2*max(c2,cd2))
 # Pairing inverse estimates in the actual chart: U normalization removes
 # V condition; V M^-1 V^T equals U M0^-1 U^T exactly.
 J=mul(V,mul(Mi,tp(V)));C=mul(diag([Z(q)for q in scaleq]),mul(J,diag([Z(q)for q in scaleq])));Z2=max(v.abs2()for r in C for v in r);Ob=mul(W,mul(Mi,adj(L)));ck('literal_oblique_projector',mul(Ob,Ob)==Ob,n*n)
 ck('actual_pairing_inverse_frobenius_transfer',fnorm2(Ob)<=K2*Bmax*Bmax*G2*fnorm2(J));ck('actual_symmetric_inverse_frame_bound',fnorm2(J)*bmin*bmin<=s*s*Z2)
 for i in range(s):
  ww=weights[:];ww[i]+=bs[i];fi=det(moment(V,ww))/det(M);ck('actual_rank_one_det_coefficient',fi-1==C[i][i]);
  for j in range(i):
   wj=weights[:];wj[j]+=bs[j];fj=det(moment(V,wj))/det(M);ww2=ww[:];ww2[j]+=bs[j];fij=det(moment(V,ww2))/det(M);ck('actual_rank_two_det_coefficient',fij-fi-fj+1==C[i][i]*C[j][j]-C[i][j]**2)
# Arbitrary off-circle complex labels; repeated multiplicity groups and known
# distinct roots via barycentric moment annihilation.
for s,k in ((4,2),(5,3),(7,3),(8,4)):
 for rep in range(3):
  zs=[Z(F(i+1,3),F(i*i+rep,5))for i in range(s)];roots=[Z(F(j+2,7),F(2*j+rep+1,11))for j in range(k)];ms=[1+(i+rep)%2 for i in range(s)];check_case(zs,roots,ms,False,list(range(s)),rep)
# Real input with arbitrary complex-conjugate labels and roots, active
# multiplicity groups; two-sided Krylov is actual real bank.
for rep in range(5):
 zs=[Z(-3),Z(4),Z(1,2),Z(1,-2),Z(-2,3),Z(-2,-3)];pairs=[0,1,3,2,5,4];ms=[1,2,2,2,1,1];roots=[Z(F(rep+1,7)),Z(F(rep+2,11),F(2,5)),Z(F(rep+2,11),-F(2,5))];check_case(zs,roots,ms,True,pairs,rep)
# Deliberate offdiagonal-inverse blind spots. Use raw rational real coordinate
# increments; the proof's sqrt(2) normalizations cost exactly their stated
# constant factors, while this checker uses no floating approximations.
for real in (True,False):
 for q in (4,16,128,2**14):
  e=F(1,q)
  if real:
   V=[[Z(1),Z()],[Z(),Z(1)],[Z(e),Z(0,e)],[Z(e),Z(0,-e)]];w=[Z(),Z(),Z(0,-F(1,2)/(e*e)),Z(0,F(1,2)/(e*e))];dirs=[[Z(1),Z(),Z(),Z()],[Z(),Z(1),Z(),Z()],[Z(),Z(),Z(1),Z(1)],[Z(),Z(),Z(0,1),Z(0,-1)]]
  else:
   V=[[Z(1),Z()],[Z(),Z(1)],[Z(e),Z(e)]];w=[Z(-1),Z(-1),Z(1/(e*e))];dirs=eye(3)
  M=moment(V,w);ck('literal_inverse_offdiagonal_witness',M==[[Z(),Z(1)],[Z(1),Z()]])
  C=mul(V,mul(inv(M),tp(V)));mx=max(x.abs2()for r in C for x in r);ck('offdiagonal_not_seen_by_first_derivatives',max(C[i][i].abs2()for i in range(len(V)))<mx/4 and C[0][1].abs2()==mx)
  coeff=[];dets=det(M)
  def rcoef(d):
   p=det(moment(V,[a+b for a,b in zip(w,d)]))/dets;m=det(moment(V,[a-b for a,b in zip(w,d)]))/dets;return (p-m)/2,(p+m)/2-1
  for i,d in enumerate(dirs):
   coeff.append(rcoef(d));
   for j in range(i): coeff.append(rcoef([a+b for a,b in zip(d,dirs[j])]))
  ck('actual_finite_ray_second_coefficient_detection',max(b.abs2()for a,b in coeff)>=mx*mx/4)
  # Direct affine line along first two real axes has roots +/-1, captures
  # the large inverse even though both individual diagonal sensitivities 0.
  d=[a+b for a,b in zip(dirs[0],dirs[1])];ck('literal_rank_two_near_singularity',det(moment(V,[a+b for a,b in zip(w,d)]))==0)
# Exact conditional covariance metric transformation: positive covariance
# ordering after row isometry (Sylvester PSD checks on selected minors).
for n in range(2,10):
 X=eye(n)
 for i in range(n):
  for j in range(i+1,n):X[i][j]=Z(rng.randrange(-2,3))
 C=mul(adj(X),X);Mi=inv(C);lo=F(1,fnorm2(Mi)); # <= reciprocal operator norm, conservatively tiny
 for i in range(n):
  ck('actual_conditional_variance_lower',1/Mi[i][i].a>=lo)
# Polynomial probability/degree constants, exact rational counting.
for s in range(2,100):
 S0=sum(2*s*(k+s)for k in range(1,s));dirs=(2*s)*(2*s+1)//2;ck('all_stage_weight_tail_budget',S0<=3*s**3);ck('actual_ray_count_budget',s*dirs<=3*s**3)
print(json.dumps(dict(sorted(counts.items())),sort_keys=True,separators=(',',':')))
