"""Generate tangent triples by arbitrary exact reframing of a shared-factor rank-two pair."""
import json,itertools,collections,math,time
from fractions import Fraction as Q
import numpy as np
import flint
s=open('fmm_a838_rational_tangent_secant_lift.py').read().split('dirs=list')[0];exec(s)
def span2(x,u,v):
 i=next((i for i,t in enumerate(u)if t),None)
 if i is None:return
 j=next((j for j in range(len(u))if u[i]*v[j]!=u[j]*v[i]),None)
 if j is None:return
 w=u[i]*v[j]-u[j]*v[i]
 s=Q(x[i]*v[j]-x[j]*v[i],w);t=Q(u[i]*x[j]-u[j]*x[i],w)
 if all(y==s*a+t*b for y,a,b in zip(x,u,v)):return (s,t)
def roots(C):
 p,q,r=(list(C)+[Q(0)]*3)[:3]
 if not r:return [-p/q]if q else []
 delta=q*q-4*p*r
 if delta<0:return []
 a,b=math.isqrt(delta.numerator),math.isqrt(delta.denominator)
 if a*a!=delta.numerator or b*b!=delta.denominator:return []
 return set(((-q+Q(a,b))/(2*r),(-q-Q(a,b))/(2*r)))
def polynomial_span(T,H,X,q):
 i,j=[a for a in range(3)if a!=q]
 R=[i0 for i0 in range(313)if i0 not in H]
 A0=[np.multiply.outer(T[i0][i],T[i0][j]).ravel().astype(np.int64)for i0 in R]
 P=[[Q(0)]*(D[i]*D[j])for j0 in range(len(X[i])+len(X[j])-1)]
 for u,x in enumerate(X[i]):
  for v,y in enumerate(X[j]):
   for k,h in enumerate(x):
    if not h:continue
    for l,a in enumerate(y):
     if a:P[u+v][k*D[j]+l]+=a*h
 while len(P)>1 and not any(P[-1]):P.pop()
 lcm=math.lcm(*(x.denominator for A in P for x in A if x))
 p0=next(p for p in (101,103,107,109)if lcm%p);B0={}
 for A in A0:
  y=A%p0
  while np.any(y):
   i0=int(np.flatnonzero(y)[0])
   if i0 not in B0:B0[i0]=(y*pow(int(y[i0]),-1,p0))%p0;break
   y=(y-y[i0]*B0[i0])%p0
 if len(B0)!=len(R):return 'ambiguous_modulus',None
 W=[]
 for A in P:
  y=np.array([int(lcm*x)%p0 for x in A],dtype=np.int64)
  for i0 in sorted(B0):
   if y[i0]:y=(y-y[i0]*B0[i0])%p0
  W.append(y)
 if np.any(W[-1]) and not any(not np.any(sum(pow(l,t,p0)*y for t,y in enumerate(W))%p0)for l in range(p0)):
  return 'excluded_mod_all_rational_parameters',None
 J=list(B0)
 M=flint.fmpq_mat([[int(x[i0])for x in A0]for i0 in J])
 YY=M.solve(flint.fmpq_mat([[str(v[i0])for v in P]for i0 in J]))
 coeff=[[Q(str(YY[i0,t]))for i0 in range(len(R))]for t in range(len(P))]
 res=[]
 for v in range(len(P)):
  y=P[v].copy()
  for c,A in zip(coeff[v],A0):
   if c:
    for j0 in np.flatnonzero(A):y[int(j0)]-=c*int(A[j0])
  res.append(y)
 first=next((x for x in zip(*res)if any(x)),None)
 for l in roots(first)if first else [Q(0)]:
  if any(sum(x*l**j for j,x in enumerate(t))for t in zip(*res)):continue
  C={i0:sum(V[j0]*l**t for t,V in enumerate(coeff))for j0,i0 in enumerate(R)}
  return 'exact_parameter',(l,C)
 return 'excluded_exact',None
F0=json.load(open('FMM-A838-rational-tangent-secant-lift.json'))
out=[];t0=time.monotonic();found=None
for seed in F0['results'][:a.limit]:
 if time.monotonic()-t0>a.seconds:break
 f=seed['seed'];T=load(f);assert T is not None
 G=[list(map(normal,x))for x in T]
 L=[tuple(t[k][0]for k in range(3))for t in G]
 stat=collections.Counter();R0=[]
 for c in range(3):
  S=collections.defaultdict(list)
  for j,l in enumerate(L):S[l[c]].append(j)
  a0,b=[k for k in range(3)if k!=c]
  for C,I0 in S.items():
   for i,j in itertools.combinations(I0,2):
    if time.monotonic()-t0>a.seconds:break
    u0,u1=T[i][a0],T[j][a0];v0,v1=T[i][b],T[j][b]
    if L[i][a0]==L[j][a0]or L[i][b]==L[j][b]:continue
    stat['same_axis_pairs']+=1
    w0,w1=G[i][c][1],G[j][c][1]
    for k,W in enumerate(L):
     if k in (i,j)or W[c]==C:continue
     AA=span2(W[a0],u0,u1)
     if AA is None:continue
     BB=span2(W[b],v0,v1)
     if BB is None:continue
     stat['two_span_contacts']+=1
     if AA[1]*BB[1]*w0+AA[0]*BB[0]*w1:continue
     stat['tangent_contact']+=1
     m=0 if AA[0]else 1;n=0 if BB[0]else 1
     D0=[[w0,0],[0,w1]];eta=[Q(D0[m][r])/AA[m]for r in range(2)]
     xi=[(Q(D0[r][n])-AA[r]*eta[n])/BB[n]for r in range(2)]
     assert all(xi[r]*BB[t]+AA[r]*eta[t]==D0[r][t]for r,t in itertools.product(range(2),repeat=2))
     X=[None]*3;Astar=[None]*3;Astar[a0]=W[a0];Astar[b]=W[b];Astar[c]=C
     X[a0]=[plus(times(u0,xi[0]),times(u1,xi[1])),W[a0]]
     X[b]=[plus(times(v0,eta[0]),times(v1,eta[1])),times(W[b],-1)]
     X[c]=[times(W[c],math.prod(v for x,v in G[k]))]
     for q in range(3):
      st,z=polynomial_span(T,{i,j,k},X,q);stat[st]+=1;R0.append([c,i,j,k,q,st])
      if z is None:continue
      l,V=z
      Z=[tuple(sum(f0*(l**m)for m,f0 in enumerate(z))for z in zip(*XX))for XX in X]
      U=[]
      for h,t in enumerate(T):
       if h in {i,j,k}:continue
       t=list(t)
       if V[h]:t[q]=plus(t[q],Z[q],-V[h])
       U.append(tuple(t))
      P=[plus(x,z)for x,z in zip(Astar,Z)];M=[plus(x,z,-1)for x,z in zip(Astar,Z)]
      P[2]=times(P[2],Q(1,2));M[2]=times(M[2],Q(-1,2))
      U.extend([P,M]);assert len(U)==312 and expand(U)==truth
      found='FMM-A839-779-rational-exact-312-tangent-pair.json'
      with open(found,'x')as file:
       json.dump(dict(n=[7,7,9],m=312,**{s:[[str(x)for x in v]for v in V0]for s,V0 in zip('uvw',zip(*U))}),file,separators=(',',':'));file.write('\n')
      print('VERIFIED',found,f,i,j,k,c,q,l,flush=True)
      break
     if found:break
    if found:break
   if found:break
  if found:break
 out.append(dict(seed=f,stats=stat,tests=R0));print(f,dict(stat),'verified',found,flush=True)
 if found:break
with open('FMM-A839-tangent-pair-rebased-secant.json','x')as f:
 json.dump(dict(results=out,full_rank312=found),f,indent=2);f.write('\n')
print('seeds',len(out),'total tangent contacts',sum(v['stats']['tangent_contact']for v in out),'verified',found,flush=True)
