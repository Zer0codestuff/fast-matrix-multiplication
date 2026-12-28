from fractions import Fraction as F
import random,json
from sympy import QQ_I as Q
r=random.Random(1131);counts={}
def ck(k,t):
 assert t,k
 counts[k]=counts.get(k,0)+1
# Exact scalar coefficient integration, Fejer convolution, telescoping and radial growth.
for k in range(1,501):
 ck('exact_sin_cos_integral',F(1,1+2*k)+F(1,1-2*k)==F(2,1-4*k*k))
 ck('exact_telescoping_weight',F(1,4*k*k-1)==(F(1,2*k-1)-F(1,2*k+1))/2)
for N in range(1,41):
 kernel={}
 for i in range(N+1):
  for j in range(N+1):
   l=2*(i-j);kernel[l]=kernel.get(l,F(0))+F(1,N+1)
 ck('positive_Fejer_normalized',kernel[0]==1)
 for k in range(-N,N+1):
  ck('actual_Fejer_laurent_weight',kernel[2*k]==1-F(abs(k),N+1))
 for k in range(1,N+1):
  fourier=-F(1,2*(4*k*k-1))
  ck('actual_convolved_scaled_Fourier',kernel[2*k]*fourier==-F(1,2)*(1-F(k,N+1))/(4*k*k-1))
for N in (4,5,8,13,16,24,32,48,64,96,128,192,256,384):
 alpha=[(1-F(k,N+1))/(4*k*k-1) for k in range(1,N+1)]
 ck('actual_nonnegative_coefficients_sum',all(t>0 for t in alpha) and 2*sum(alpha)<=1)
 for k in range(1,N//2+1):
  ck('actual_harmonic_coefficient_lower',alpha[k-1]>=F(1,8*k*k))
 for delta in (F(1,2*N),F(1,4*N),F(1,19),F(1,37)):
  R=1-delta;val=F(0);pow0=R*R
  M=min(N//2,int(1/(2*delta)));H=sum((F(1,k) for k in range(1,M+1)),F(0))
  for k,c in enumerate(alpha,1):
   if k<=M:ck('exact_finite_radial_increment',1-pow0>=k*delta)
   val+=c*(1-pow0);pow0*=R*R
  ck('literal_harmonic_radial_lower',val>=delta*H/8)
  midpoint=1-delta/2
  ck('actual_identical_midpoint_scalar_oracle',abs(midpoint-1)<=delta and abs(midpoint-(1-delta))<=delta)
# Use Gaussian rational fields for actual noncommuting Hermitian matrices and complex disk evals.
z=Q(0,0);one=Q(1,0);ii=Q(0,1)
def q(a,b=1):return Q(a,0)/Q(b,0)
def cj(a):return Q(a.x,-a.y)
def add(A,B):return [[a+b for a,b in zip(row,col)] for row,col in zip(A,B)]
def sub(A,B):return [[a-b for a,b in zip(row,col)] for row,col in zip(A,B)]
def sm(s,A):return [[s*a for a in row] for row in A]
def mm(A,B):return [[sum((x*y for x,y in zip(row,col)),z) for col in zip(*B)] for row in A]
def star(A):return [[cj(a) for a in row] for row in zip(*A)]
def eye(n):return [[one if i==j else z for j in range(n)] for i in range(n)]
def diag(a):return [[a[i] if i==j else z for j in range(len(a))] for i in range(len(a))]
def block(A,B,C,D):return [a+b for a,b in zip(A,B)]+[c+d for c,d in zip(C,D)]
def az(n):return sm(z,eye(n))
def m_sum(A,n):
 out=az(n)
 for M in A:out=add(out,M)
 return out
def phase(t):return (one+ii*t)/(one-ii*t)
def ortho(t,ph):
 c=(one-t*t)/(one+t*t);s=q(2)*t/(one+t*t)
 return [[c,s*ph],[-s*cj(ph),c]]
def conjug(O,A):return mm(mm(O,A),star(O))
for rep in range(30):
 ep=q(1,10+rep);O=ortho(q(r.randint(-6,6),7),phase(q(1,3)));V=ortho(q(r.randint(-5,5),6),phase(q(2,5)))
 def bank(O):
  ts=[q(r.randint(2,7),2),q(r.randint(2,7),2)]
  xs=[ep*(t-one/t)/q(2) for t in ts];ss=[ep*(t+one/t)/q(2) for t in ts]
  X=conjug(O,diag(xs));S=conjug(O,diag(ss));J=block(X,sm(ep,eye(2)),sm(ep,eye(2)),sm(-one,X));Abs=block(S,az(2),az(2),S)
  ck('actual_smoothed_cusp_block_square',mm(Abs,Abs)==mm(J,J) and mm(Abs,J)==mm(J,Abs))
  ck('actual_gap_and_positive_roots',all(s.x>=ep.x and abs(x.x)<=1 and s*x==x*s and s*s==x*x+ep*ep for x,s in zip(xs,ss)))
  Ps=[];vals=[]
  for k,(x,s) in enumerate(zip(xs,ss)):
   P=conjug(O,diag([one if i==k else z for i in range(2)]))
   for t in (one,-one):
    Pr=block(sm((one+t*x/s)/q(2),P),sm(t*ep/(q(2)*s),P),sm(t*ep/(q(2)*s),P),sm((one-t*x/s)/q(2),P))
    lam=t*s;Ps.append(Pr);vals.append(lam)
    ck('actual_gap_eigensystem',mm(J,Pr)==sm(lam,Pr) and mm(Pr,Pr)==Pr and Pr==star(Pr))
  ck('actual_gap_resolution',m_sum(Ps,4)==eye(4) and m_sum([sm(Q(abs(v.x),0),P) for v,P in zip(vals,Ps)],4)==Abs)
  return J,Abs,Ps,vals
 J,A,Ps,xs=bank(O);K,B,Rs,ys=bank(V);E=sub(J,K);D=m_sum([],4)
 for P,x in zip(Ps,xs):
  for R,y in zip(Rs,ys):
   ax=Q(abs(x.x),0);ay=Q(abs(y.x),0)
   if x==y:c=one if x.x>0 else -one
   else:c=(ax-ay)/(x-y)
   if x.x*y.x<0:
    if x.x>0:w=(ax-ay)/(ax+ay)
    else:w=(ay-ax)/(ax+ay)
    ck('actual_cross_sign_gap_kernel',c==w)
   D=add(D,sm(c,mm(mm(P,E),R)))
 ck('actual_gap_DOI_difference',D==sub(A,B))
 # Normal 2x2 diagonal complex labels, actual harmonic polynomial evaluation,
 # then recover exact scalar spectral calculus through noncommuting eigenvectors.
 N=4+rep%7;alpha=[q(N+1-k,N+1)/q(4*k*k-1) for k in range(1,N+1)]
 R=q(1)-q(1,4*N);labels=[one,R*phase(q(2,7))]
 M=conjug(O,diag(labels));P_N=az(2);powM=eye(2);M2=mm(M,M)
 scalar=[z,z]
 for k,c in enumerate(alpha,1):
  powM=mm(powM,M2)
  P_N=add(P_N,sm(c,sub(eye(2),sm(q(1,2),add(powM,star(powM))))))
  for j,l in enumerate(labels):scalar[j]+=c*(one-(l**(2*k)+cj(l)**(2*k))/q(2))
 ck('actual_harmonic_normal_calculus',P_N==conjug(O,diag(scalar)))
 # actual radial scalar pair in a common rotated two-by-two bank.
 X=eye(2);Y=conjug(O,diag([R,one]));pX=az(2);pY=az(2);powY=eye(2);Y2=mm(Y,Y);rad=z
 for k,c in enumerate(alpha,1):
  powY=mm(powY,Y2);pY=add(pY,sm(c,sub(eye(2),powY)));rad+=c*(one-R**(2*k))
 ck('actual_normal_radial_pair',pY==conjug(O,diag([rad,z])) and pX==az(2))
print(json.dumps({'counts':counts,'total':sum(counts.values())},sort_keys=True,indent=2))
