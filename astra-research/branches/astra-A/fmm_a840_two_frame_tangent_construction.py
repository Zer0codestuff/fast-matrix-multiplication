"""Simultaneous rank-two frames to create a genuine odd-characteristic tangent triple."""
import collections,itertools,json,math,time
from fractions import Fraction as Q
s=open('fmm_a839_tangent_pair_rebased_secant.py').read().split("F0=json.load")[0]
exec(s)
def lincomb(V,C):
 return tuple(sum(v[j]*x for v,x in zip(V,C))for j in range(len(V[0])))
def line_normal(W):
 q=next(x for x in W if x);return tuple(Q(x)/q for x in W)
def basis_projective(V):
 D=[]
 for w in V:
  if not any(w):continue
  if not D or line_normal(w)!=line_normal(D[0]):D.append(w)
  if len(D)==2:break
 return D
def meet(A,B):
 n=len(A)+len(B);M={}
 V=[*A,*[times(b,-1)for b in B]]
 for l in range(len(V[0])):
  R=[Q(v[l])for v in V]
  for j,u in sorted(M.items()):
   if R[j]:
    s=R[j];R=[x-s*y for x,y in zip(R,u)]
  z=next((k for k,x in enumerate(R)if x),None)
  if z is not None:
   a=R[z];M[z]=[x/a for x in R]
   if len(M)==n:return []
 D=[]
 for j in range(n):
  if j in M:continue
  C=[Q(0)]*n;C[j]=Q(1)
  for z,u in sorted(M.items(),reverse=True):C[z]=-sum(x*y for k,(x,y)in enumerate(zip(u,C))if k!=z)
  D.append(lincomb(A,C[:len(A)]))
 return basis_projective(D)
def vecs(X):
 if len(X)<2:return X
 a,b=X
 return [a,b,plus(a,b),plus(a,b,-1),plus(a,b,2)]
def vanish(B0,f):
 J=[f(v)for v in B0]
 if not any(J):return B0
 if len(B0)==1:return []
 return [lincomb(B0,[J[1],-J[0]])]
def lift_half(P,axes,G,c2,i2,j2):
 ax=axes;u,v=[k for k in range(3)if k!=c2]
 A,s=t0[i2],t0[j2]
 x=span2(P[u],A[u],s[u]);y=span2(P[v],A[v],s[v]);assert x is not None and y is not None
 w=[G[i2][c2][1],G[j2][c2][1]]
 q=x[0]*y[0]/w[0]+x[1]*y[1]/w[1]
 if not q:return None
 lam=1/q
 R=[[Q(w[i])*(i==j)-lam*x[i]*y[j]for j in range(2)]for i in range(2)]
 i,j=next((i,j)for i,j in itertools.product(range(2),repeat=2)if R[i][j])
 U=[R[k][j]for k in range(2)];V=[R[i][k]/R[i][j]for k in range(2)]
 assert all(U[i]*V[j]==R[i][j]for i,j in itertools.product(range(2),repeat=2))
 terms=[list(P),[None]*3];terms[0][u]=times(P[u],lam)
 terms[1][u]=lincomb([A[u],s[u]],U);terms[1][v]=lincomb([A[v],s[v]],V);terms[1][c2]=P[c2]
 return terms
F0=json.load(open('FMM-A838-rational-tangent-secant-lift.json'))
out=[];tstart=time.monotonic();found=None
for seed in F0['results'][:a.limit]:
 if time.monotonic()-tstart>a.seconds:break
 f=seed['seed'];t0=load(f);assert t0 is not None
 G=[list(map(normal,x))for x in t0];L=[tuple(v[k][0]for k in range(3))for v in G]
 P0=[]
 for c in range(3):
  S=collections.defaultdict(list);a0,b=[k for k in range(3)if k!=c]
  for j,l in enumerate(L):S[l[c]].append(j)
  for C,I0 in S.items():
   for i,j in itertools.combinations(I0,2):
    if L[i][a0]!=L[j][a0]and L[i][b]!=L[j][b]:P0.append((c,i,j))
 R0=[];stat=collections.Counter()
 for c,i,j in P0:
  if time.monotonic()-tstart>a.seconds:break
  a0,b=[k for k in range(3)if k!=c]
  C=L[i][c];A1=[t0[i][a0],t0[j][a0]];B1=[t0[i][b],t0[j][b]]
  w0,w1=G[i][c][1],G[j][c][1]
  for c2,i2,j2 in P0:
   if len({i,j,i2,j2})!=4 or c==c2 and L[i2][c2]==C:continue
   stat['double_frames']+=1
   S0={k:[t0[i2][k],t0[j2][k]]if k!=c2 else [L[i2][k]]for k in range(3)}
   X=meet(A1,S0[a0])
   if not X:continue
   Y=meet(B1,S0[b])
   if not Y:continue
   stat['two_span_common_contacts']+=1
   for A in vecs(X):
    alpha=span2(A,*A1);assert alpha is not None
    def orth(B):
     C0=span2(B,*B1);assert C0 is not None
     return alpha[1]*C0[1]*w0+alpha[0]*C0[0]*w1
    for B0 in vecs(vanish(Y,orth)):
     assert not orth(B0)
     stat['tangent_hits']+=1
     for C2 in vecs(S0[c]):
      if line_normal(C2)==line_normal(C):continue
      P=[None]*3;P[a0]=A;P[b]=B0;P[c]=C2
      Z=lift_half(P,(a0,b,c),G,c2,i2,j2)
      if Z is None:continue
      T=t0.copy();T[i2],T[j2]=Z;assert expand(T)==truth
      R0.append(dict(primary=[c,i,j],second=[c2,i2,j2],corner_free=i2,
          changes=[[[str(x)for x in v]for v in t]for t in Z]))
      stat['proved_frames']+=1
   if len(R0)>=32:break
  if len(R0)>=32:break
 print(f,dict(stat),'verified reframe',len(R0),flush=True)
 out.append(dict(seed=f,stats=stat,reframes=R0))
 if sum(len(W['reframes'])for W in out)>=32:break
with open('FMM-A840-two-frame-tangent-construction.json','x')as f:
 json.dump(dict(results=out,total_reframes=sum(len(W['reframes'])for W in out)),f,indent=2);f.write('\n')
print('verified reframes',sum(len(W['reframes'])for W in out),'seeds',len(out),flush=True)
