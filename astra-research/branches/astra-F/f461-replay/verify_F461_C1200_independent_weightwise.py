"""Independent C1200 replay: full intersections in separate total weights, FLINT exact."""
from pathlib import Path
from itertools import product
from collections import defaultdict, Counter
from hashlib import sha256
import json
from flint import fmpq as Q,fmpq_mat as M,nmod_mat as Mp
p=Path(__file__).parent
A=list(product(range(2),repeat=2))
B=[(j,k)for j,k in product(range(2),range(3))if(j,k)!=(1,1)]
C=list(product(range(2),range(3)))
d=list(map(len,[A,B,C]));pairs=((0,1),(0,2),(1,2));axes=list(map(range,d))
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
ev=list(zip(*([list(int(j==i)for j in range(5))for i in range(5)])))
u0,u1,v0,v1,w2=ev
U=(u0,u1);V=(v0,v1);W=(v0,v1,w2)
ch=[[sub(V[j],U[i])for i,j in A],[sub(W[k],V[j])for j,k in B],[sub(U[i],W[k])for i,k in C]]
root=(sub(u0,u1),sub(v0,v1))
def rb(A0):
 if not A0:return [],[]
 z,r=M(A0).rref();m=z.ncols()
 L=[[z[i,j]for j in range(m)]for i in range(r)]
 return L,[next(j for j,v in enumerate(l)if v)for l in L]
def ker(A0,n):
 L,J=rb(A0);Z=[]
 for i in range(n):
  if i in J:continue
  x=[Q(0)]*n;x[i]=Q(1)
  for j,l in zip(J,L):x[j]=-l[i]
  Z.append(x)
 return Z
def rank(A0):return M(A0).rank()if A0 else 0
def codims(bounds,r):
 if not bounds:
  if r==0:yield ()
  return
 for k in range(min(r,bounds[0])+1):
  for z in codims(bounds[1:],r-k):yield (k,)+z
def BQ(a,b):
 return (B.index((a,b)),1)if(a,b)!=(1,1)else (B.index((0,0)),-1)
T={}
for i,j,k in product(range(2),range(2),range(3)):
 b,s=BQ(j,k);T[A.index((i,j)),b,C.index((i,k))]=s
assert len(T)==12
Tx=list(product(*axes))
weight=lambda x:plus(plus(ch[0][x[0]],ch[1][x[1]]),ch[2][x[2]])
def delta_factor(g,axis,f):
 if axis==0:
  i,j=A[f]
  return [(A.index((1,j)),-1)]if g==0 and i==0 else [(A.index((i,0)),1)]if g==1 and j==1 else []
 if axis==2:
  i,j=C[f]
  return [(C.index((0,j)),1)]if g==0 and i==1 else [(C.index((i,1)),-1)]if g==1 and j==0 else []
 if g==0:return []
 i,j=B[f];L=[]
 if i==0:
  k,c=BQ(1,j);L.append((k,-c))
 if j==1:
  k,c=BQ(i,0);L.append((k,c))
 return L
for g in range(2):
 S=Counter()
 for xyz,v in T.items():
  assert not any(weight(xyz))
  for a in range(3):
   for j,w in delta_factor(g,a,xyz[a]):
    x=list(xyz);x[a]=j;S[tuple(x)]+=v*w
 assert not any(S.values())
S=defaultdict(list)
for x in Tx:S[weight(x)].append(x)
S=dict(sorted(S.items()))
def build(a,b):
 c=3-a-b;groups=defaultdict(list)
 for i,j in product(axes[a],axes[b]):groups[plus(ch[a][i],ch[b][j])].append((i,j))
 def lift(i,j,k):
  x=[0]*3;x[a],x[b],x[c]=i,j,k
  return tuple(x)
 native={}
 for w,I in groups.items():
  N=[[T.get(lift(i,j,k),0)for i,j in I]for k in axes[c]]
  R,J=rb(N);F=[i for i in range(len(I))if i not in J]
  native[w]=(I,R,J,F)
 assert sum(len(R)for _,R,_,_ in native.values())==d[c]
 def proj(w,x):
  I,R,J,F=native[w]
  return [x[k]-sum(x[j]*r[k]for j,r in zip(J,R))for k in F]
 diagrams={}
 for w,(I,R,J,F)in native.items():
  for g in range(2):
   z=plus(w,root[g]);D0=native.get(z)
   if D0 is None:
    assert all(not(delta_factor(g,b,I[k][1])or delta_factor(g,a,I[k][0]))for k in F)
    continue
   Dg=[]
   for ix in F:
    u,v=I[ix];c0=Counter()
    for j,k in delta_factor(g,a,u):c0[j,v]+=k
    for j,k in delta_factor(g,b,v):c0[u,j]+=k
    Dg.append(proj(z,[c0[x]for x in D0[0]]))
   diagrams[w,g]=Dg
 order=sorted(native,key=lambda w:-(w[0]-w[1]+w[2]-w[3]))
 budgets=tuple(len(native[w][3])for w in order)
 envelope=[];tot=0
 for n in codims(budgets,8-d[c]):
  tot+=1;G={};H={};flag=True
  for w,k,q in zip(order,n,budgets):
   I,R,J,F=native[w]
   if k==0:G[w]=[];H[w]=R;continue
   eq=[]
   for g in range(2):
    val=diagrams.get((w,g))
    if val is None:continue
    z=plus(w,root[g]);L=native[z][3]
    assert z in G
    eq.extend([[sum(x*y for x,y in zip(z0,v))for v in val]for z0 in ker(G[z],len(L))])
   K=ker(eq,q)
   if len(K)<k:break
   if len(K)!=k:flag=False
   G[w]=K
   R0=[]
   for z0 in K:
    z=[Q(0)]*len(I)
    for i,v in zip(F,z0):z[i]=v
    R0.append(z)
   H[w]=R+R0
  else:
   # Direct total-weight constraint matrices, not AB parameterization.
   TQ={}
   for t,X in S.items():
    R=[]
    for v in axes[c]:
     w=sub(t,ch[c][v])
     if w not in H:continue
     Y=native[w][0];P={y:k for k,y in enumerate(Y)}
     for e in ker(H[w],len(Y)):
      R.append([e[P[s[a],s[b]]]if s[c]==v else Q(0)for s in X])
    TQ[t]=R
   envelope.append((flag,{w:len(native[w][1])+k for w,k in zip(order,n)},TQ))
 return native,envelope,tot
P=1009
def mod(x):
 x=Q(x)
 return int(x.numerator)*pow(int(x.denominator),-1,P)%P
J=[build(*z)for z in pairs]
G=[z[1]for z in J]
F=[[{w:[[mod(x)for x in r]for r in e[2][w]]for w in S}for e in z]for z in G]
counts=[(J[a][2],len(z),sum(j[0]for j in z))for a,z in enumerate(G)]
assert counts==[(91,5,5),(498,20,14),(5886,100,59)]
print('envelope counts',counts,flush=True)
dist=Counter();errors=[];count=0
def violation(X,H):
 # X consists only of weight-homogeneous kernel basis vectors.
 for j,(a,b)in enumerate(pairs):
  c=3-a-b
  for w,I0 in J[j][0].items():
   I=I0[0];L=[]
   for V in X:
    for s in axes[c]:
     q=[]
     for x,y in I:
      z=[0,0,0];z[a],z[b],z[c]=x,y,s
      q.append(V.get(tuple(z),Q(0)))
     if any(q):L.append(q)
   r=rank(L)
   if r>H[j][w]:return (j,w,r,H[j][w])
 return None
for i,j,k in product(*(range(len(z))for z in G)):
 H=[G[0][i],G[1][j],G[2][k]]
 E=[F[0][i],F[1][j],F[2][k]]
 d0=0
 for w,S0 in S.items():
  rows=E[0][w]+E[1][w]+E[2][w]
  r=Mp(rows,P).rank()if rows else 0
  d0+=len(S0)-r
 if d0<8:continue
 K={}
 for w,S0 in S.items():
  rows=H[0][2][w]+H[1][2][w]+H[2][2][w]
  K[w]=[{x:z for x,z in zip(S0,vec)if z}for vec in ker(rows,len(S0))]
 n=sum(map(len,K.values()))
 assert n in (8,9)
 dist[n]+=1
 alloc=[z[1]for z in H]
 if n==8:
  b=violation(sum(K.values(),[]),alloc);assert b is not None
  L=[b]
 else:
  assert sorted(len(v)for v in K.values()if v)==[1,1,1,3,3]
  L=[]
  for w,v in K.items():
   if not v:continue
   b=violation(sum((x for u,x in K.items()if u!=w),[]),alloc);assert b is not None
   L.append([w,b])
 errors.append(dict(i=i,j=j,k=k,dimension=n,violations=L))
print('exact survivors of modular rejection',dist,flush=True)
assert dict(dist)=={8:11,9:1}
U=(p.parent.parent/'astra-C'/'C-FMM-1185-WIDTH3-RANKTWO-MASK-UPPER9.json').read_bytes()
assert sha256(U).hexdigest()=='5d67fa58649b16239a67ad68c06f71a1d0ce0dafd8d9518e9c63c4f1509759c9'
D=json.loads(U);tt=D['terms'];g=D['group'];assert g==3 and len(tt)==27
O=Counter()
for j in range(0,len(tt),g):
 for a,b,c in product(*tt[j:j+g]):
  O[a[0],b[0],c[0],a[1]+b[1]+c[1]]+=a[2]*b[2]*c[2]
P0={}
for i,k,j in product((1,2,3),(1,2),(1,2)):
 a,b,c=10*i+k,10*k+j,10*i+j
 if a==21:P0[12,b,c,0]=-1
 else:P0[a,b,c,0]=1
assert {k:v for k,v in O.items()if v and k[-1]<=0}==P0
print('9 ordered Laurent products, independent native mask target all constants exact; all negative coefficients zero',flush=True)
(p/'verify_F461_C1200_independent_weightwise.json').write_text(json.dumps(dict(envelopes=counts,refinements=errors,upper=9),indent=2)+'\n')
