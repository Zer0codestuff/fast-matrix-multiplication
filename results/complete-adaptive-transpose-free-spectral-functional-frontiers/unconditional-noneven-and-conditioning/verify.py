#!/usr/bin/env python3
"""Exact finite algebra checks. No Gaussian draws, distribution simulation or speed claim."""
from fractions import Fraction as F
from collections import Counter
import math, json, random
R=random.Random(2612261307); C=Counter()
def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def tr(A): return [list(z) for z in zip(*A)]
def mm(A,B): return [[sum(x*y for x,y in zip(a,b)) for b in tr(B)] for a in A]
def mv(A,x): return [sum(a*b for a,b in zip(row,x)) for row in A]
def add(A,B): return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def sc(A,t): return [[t*x for x in a] for a in A]
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def outer(x,y): return [[a*b for b in y] for a in x]
def col(A,i): return [a[i] for a in A]
def eq(A,B,label):
    assert A==B,label
    C[label]+=sum(map(len,A)) if A and isinstance(A[0],list) else len(A)
def invdet(A):
    n=len(A); S=[r[:]+e for r,e in zip(A,eye(n))]; d=F(1)
    for i in range(n):
        h=next(j for j in range(i,n) if S[j][i])
        if i!=h: S[i],S[h]=S[h],S[i]; d=-d
        z=S[i][i]; d*=z; S[i]=[x/z for x in S[i]]
        for k in range(n):
            if k!=i:
                z=S[k][i]; S[k]=[x-z*y for x,y in zip(S[k],S[i])]
    return [s[n:] for s in S],d
def giv(n,a,b,c,s):
    Q=eye(n); Q[a][a]=c;Q[b][b]=c;Q[a][b]=-s;Q[b][a]=s
    return Q
def ortho(n,t=3):
    Q=eye(n)
    for _ in range(t*n):
        i,j=R.sample(range(n),2)
        c,s=R.choice([(F(3,5),F(4,5)),(F(5,13),F(-12,13)),(F(8,17),F(15,17)),(F(0),F(1))])
        Q=mm(Q,giv(n,i,j,c,s))
    return Q
# Exact precision inverse and determinant; use several rational overlaps
# spanning all signs incl near parallel, and deliberately inadmissible cases.
for n in range(2,7):
 for h in range(1,11):
  Q=ortho(n,1);u=col(Q,0)
  t=F(1-h*h,1+h*h);s=F(2*h,1+h*h)
  v=[t*x+s*y for x,y in zip(u,col(Q,1))]
  assert dot(u,u)==dot(v,v)==1 and dot(u,v)==t
  for a,b in [(F(0),F(3)),(F(1,7),F(1,11)),(F(3),F(4)),(F(20),F(1,5)),(F(7,4),F(9,8))]:
   den=1-a*b*t*t
   J=add(eye(n),add(sc(outer(u,u),-a/(1+a)),sc(outer(v,v),-b/(1+b))))
   if not den:
      C['zero_tilt_boundary']+=1
      continue
   Ji,d=invdet(J)
   assert d==den/((1+a)*(1+b))
   C['tilt_determinants']+=1
   eq(mm(J,Ji),eye(n),'literal_tilt_inverse')
   assert dot(u,mv(Ji,u))==(1+a)*(1+b*t*t)/den
   assert dot(v,mv(Ji,v))==(1+b)*(1+a*t*t)/den
   C['tilted_direction_variances']+=2
   if den>0:
    # full rank-one inverse formula checked independently
    Ja=add(eye(n),sc(outer(u,u),a));jv=mv(Ja,v)
    eq(Ji,add(Ja,sc(outer(jv,jv),b/den)),'rankone_inverse_formula')
    if a*b*t*t<=F(1,4) and abs(t)<=F(1,2*max(1,math.ceil(a),math.ceil(b))):
      assert dot(u,mv(Ji,u))<=2*(1+a) and dot(v,mv(Ji,v))<=2*(1+b)
      C['small_overlap_variance_guards']+=2
   else:
    C['inadmissible_full_tilt']+=1
# Exact moment pairs and binomial expansion/cancellation for arbitrary q
# (including odd q; q/2 is rational). Signed masses normalized separately.
for K in range(2,10):
 for M in (1,2,4):
  xs=[j**M for j in range(K+2)]; ws=[]
  for j,x in enumerate(xs):
   d=math.prod(x-y for i,y in enumerate(xs) if i!=j)
   ws.append(F(1,d))
  pos=sum(w for w in ws if w>0)
  assert pos==-sum(w for w in ws if w<0)
  ws=[w/pos for w in ws]
  moments=[sum(w*x**j for w,x in zip(ws,xs)) for j in range(K+7)]
  assert moments[:K+1]==[0]*(K+1)
  C['matched_moment_identities']+=K+1
  H=xs[-1]
  for q in (1,2,3,7,10):
   S=F(3); t=F(1,6*H); coef=F(1); coefs=[]
   for j in range(K+7):
    coefs.append(coef)
    coef*=F(q+2*j,2*(j+1))
   # Signed double-integral of the finite cross series, vs factored moments.
   direct=F(0)
   for x,w in zip(xs,ws):
    for y,z in zip(xs,ws):
     s=F(0); u=F(1); base=x*y*t*t
     for c in coefs: s+=c*u;u*=base
     direct+=w*z*s
     C['literal_amplitude_cross_terms']+=1
   fact=sum(coefs[j]*moments[j]**2*t**(2*j) for j in range(len(coefs)))
   assert direct==fact and fact>=0
   assert fact==sum(coefs[j]*moments[j]**2*t**(2*j) for j in range(K+1,len(coefs)))
   # exact finite form of geometric tilt inequality
   ordinary=sum(coefs[j]*(H*H*t*t)**j for j in range(K+1,len(coefs)))
   tilted=sum(coefs[j]*(S*H*H*t*t)**j for j in range(len(coefs)))
   assert ordinary<=tilted/S**(K+1)
   assert fact<=4*ordinary
   C['moment_cross_cancellations']+=1; C['tilted_tail_guards']+=2
# Sphere beta moments and exact coefficient-wise m.g.f. domination.
for d in range(2,48):
 m=F(1); g=F(1)
 for j in range(1,55):
  m*=F(2*j-1,d+2*j-2); g*=F(2*j-1,d)
  assert m<=g and m>0
  assert m*math.prod(d+2*i for i in range(j))==math.prod(2*i+1 for i in range(j))
  C['sphere_moment_domination']+=2
# Literal covariance block identity when other orthogonal axes are revealed.
for n in range(3,9):
 for k in range(1,n):
  Q=ortho(n,1);lam=[F(i+1,3) for i in range(k)]
  delta=F(1,37);cov=sc(eye(n),delta)
  for i,s in enumerate(lam):cov=add(cov,sc(outer(col(Q,i),col(Q,i)),s))
  ref=sc(eye(n),delta)
  for i,s in enumerate(lam):ref[i][i]+=s
  eq(mm(mm(tr(Q),cov),Q),ref,'literal_covariance_chart')
  # rotate the one unrevealed spike in the complement, freeze other axes
  i=k-1; T=giv(n,i,k,F(3,5),F(4,5));Q2=mm(Q,T)
  u=col(Q2,i)
  cov2=sc(eye(n),delta)
  for j,s in enumerate(lam):cov2=add(cov2,sc(outer(col(Q2,j),col(Q2,j)),s))
  M=mm(mm(tr(Q),cov2),Q)
  # relevant complement changed, all other axes and cross terms unchanged
  for j in range(k-1):
   for h in range(n):
    assert M[j][h]==ref[j][h] and M[h][j]==ref[h][j]
    C['frozen_other_axis_cells']+=2
  eq(mm(mm(tr(Q2),cov2),Q2),ref,'changed_hidden_axis_covariance')
# Known-spectrum full-rank involution and query simulation, square-padded hard bank.
for b in range(1,8):
 for a in range(1,b+1):
  Z=[[F(R.randrange(-9,10),R.randrange(1,8)) if i<a else F(0) for j in range(b)] for i in range(b)]
  I=eye(b);O=sc(I,0)
  A=[I[i]+Z[i] for i in range(b)]+[O[i]+sc(I,-1)[i] for i in range(b)]
  S=[I[i]+sc(Z,F(-1,2))[i] for i in range(b)]+[O[i]+I[i] for i in range(b)]
  Si=[I[i]+sc(Z,F(1,2))[i] for i in range(b)]+[O[i]+I[i] for i in range(b)]
  J=[I[i]+O[i] for i in range(b)]+[O[i]+sc(I,-1)[i] for i in range(b)]
  eq(mm(A,A),eye(2*b),'involution')
  eq(mm(S,Si),eye(2*b),'diagonalizer_inverse')
  eq(mm(mm(S,J),Si),A,'known_spectrum')
  Ai,d=invdet(A)
  eq(Ai,A,'actual_inverse')
  assert d==(-1)**b; C['actual_determinant']+=1
  for _ in range(15):
   x=[F(R.randint(-7,7),R.randint(1,4)) for i in range(b)]
   y=[F(R.randint(-7,7),R.randint(1,4)) for i in range(b)]
   z=mv(Z,y)
   eq(mv(A,x+y),[v+w for v,w in zip(x,z)]+[-v for v in y],'literal_forward_only_query')
# Exact 2-by-2 singular identity on rational parametric examples.
for i in range(1,521):
 s=F(i+3,3); z=s-1/s; W=[[F(1),z],[0,F(-1)]]
 G=mm(tr(W),W)
 assert G[0][0]+G[1][1]==s*s+1/(s*s)
 assert G[0][0]*G[1][1]-G[0][1]*G[1][0]==1
 assert s-z==1/s and z<=s<=z+1
 C['involution_gram_root_controls']+=3
print(json.dumps(dict(C),sort_keys=True,indent=2))
