"""Exact generic hyperplane cover over every annihilated-family flat of the complete Q dyad atlas."""
import argparse,collections,itertools,json,random,time
from fractions import Fraction as Q
import flint,sympy as sp
from sympy.polys.matrices import DomainMatrix
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('--seconds',type=int,default=65);p.add_argument('--flats',type=int,default=100000);a=p.parse_args()
N='FMM-A675-native-signed-aligned-full-313-exact.json'
O=json.load(open(N));F=json.load(open(f'FMM-A876-complete-rational-dyad-atlas-free{a.axis}.json'));assert F['complete']
D=[49,63,63];n=313;i,j=[k for k in range(3)if k!=a.axis]
T=list(zip(*(list(map(tuple,O[k]))for k in 'uvw')))
A=[]
for V in F['families']:
 A.append(tuple(tuple(sorted((i,Q(x))for i,x in R))for R in V['coordinates']))
P=list(range(n))
def root(j):
 while P[j]!=j:P[j]=P[P[j]];j=P[j]
 return j
for L in A:
 H=sorted({i for R in L for i,x in R})
 for j0 in H[1:]:P[root(j0)]=root(H[0])
G=collections.defaultdict(list)
for h in range(n):G[root(h)].append(h)
S=collections.defaultdict(list)
for L in A:
 H=sorted({i for R in L for i,x in R})
 h=root(H[0]);assert all(root(j0)==h for j0 in H);S[h].append(L)
def basis(V):
 if not V:return ()
 Z=flint.fmpq_mat([[str(x)for x in r]for r in V]);W,r=Z.rref()
 return tuple(tuple(Q(str(W[i,j]))for j in range(W.ncols()))for i in range(r))
def reduce(x,B):
 X=list(x)
 for r in B:
  k=next(i for i,v in enumerate(r)if v)
  c=X[k]
  if c:X=[u-c*v for u,v in zip(X,r)]
 return tuple(X)
def kernel(B,d):
 K=[next(j for j,x in enumerate(v)if x)for v in B];L=[]
 for j in range(d):
  if j in K:continue
  X=[Q(0)]*d;X[j]=Q(1)
  for k,v in zip(K,B):X[k]=-v[j]
  L.append(tuple(X))
 return L
def dot(x,y):return sum(u*v for u,v in zip(x,y))
def visit(S,H,W):
 # Construct full rational 312 from spanning hyperplane found inside one component.
 ri=[(next(i for i,x in enumerate(v)if x),v)for v in W]
 I0=[j for j,v in ri];Y=[tuple(T[l][a.axis][j]for l in H)for j in range(D[a.axis])]
 B=flint.fmpq_mat([[str(x[h])for x in S]for h in I0])
 G=B.solve(flint.fmpq_mat([[str(v[h])for v in Y]for h in I0]))
 out=[T[i]for i in range(n)if i not in H]
 for k,v in enumerate(S):
  E=collections.Counter()
  for c,h in zip(v,H):
   if c:
    for x,u in enumerate(T[h][i]):
     if u:
      for y,w in enumerate(T[h][j]):
       if w:E[x,y]+=c*u*w
  x,y=next(t for t,v in E.items()if v);r=[E[h,y]for h in range(D[i])];s=[E[x,j]/E[x,y]for j in range(D[j])]
  assert all(r[h]*s[j]==E[h,j]for h,j in itertools.product(range(D[i]),range(D[j])))
  U=[None]*3;U[i]=tuple(r);U[j]=tuple(s);U[a.axis]=tuple(Q(str(G[k,l]))for l in range(D[a.axis]))
  if any(U[a.axis]):out.append(tuple(U))
 truth={(7*a+k,9*k+j,7*j+a):1 for a,k,j in itertools.product(range(7),range(7),range(9))}
 W=collections.Counter()
 for T0 in out:
  for (i,u),(j,x),(k,y) in itertools.product(*[[(i,v)for i,v in enumerate(q)if v]for q in T0]):W[i,j,k]+=u*x*y
 assert {k:v for k,v in W.items()if v}==truth and len(out)<=312
 f=f'FMM-A877-779-rational-exact-rank{len(out)}-free{a.axis}.json'
 with open(f,'x')as file:
  json.dump(dict(n=O['n'],m=len(out),**{s:[[str(x)for x in v]for v in V]for s,V in zip('uvw',zip(*out))}),file,separators=(',',':'));file.write('\n')
 return f
out=[];t0=time.monotonic();found=None;flags=0;rng=random.Random(38403+a.axis)
for k0,H in sorted(G.items(),key=lambda z:(len(z[1]),z[1])):
 if len(H)==1:continue
 if time.monotonic()-t0>=a.seconds:break
 h=len(H);ind={v:j for j,v in enumerate(H)}
 Y=[tuple(T[l][a.axis][r]for l in H)for r in range(D[a.axis])]
 B=basis(Y);d0=len(B);q=h-d0
 if q==0:out.append(dict(anchors=H,status='full_target_rank'));continue
 K0=[i for i in range(h)if i not in {next(k for k,x in enumerate(v)if x)for v in B}]
 L=[]
 for L0 in S[k0]:
  L1=[]
  for R in L0:
   v=[Q(0)]*h
   for i0,x in R:v[ind[i0]]=x
   L1.append(tuple(v))
  P0=[tuple(w[k]for k in K0)for w in (reduce(v,B)for v in L1)]
  L.append((L1,P0))
 blocks=sorted(set(basis(P0)for X,P0 in L if basis(P0)))
 seen={()};Q0=[()];ranks=collections.Counter();best=0;ok=True
 for E in Q0:
  flags+=1
  if time.monotonic()-t0>=a.seconds or flags>=a.flats:ok=False;break
  N0=kernel(E,q);s0=len(N0)
  V0=[];F0=[]
  for V,P0 in L:
   H0=[tuple(dot(w,u)for u in N0)for w in P0]
   if not any(any(v)for v in H0):V0.extend(V);continue
   for i0,j0 in itertools.combinations(range(len(V)),2):
    K=[tuple(a*y-b*x for x,y in zip(V[i0],V[j0]))for a,b in zip(H0[i0],H0[j0])]
    if any(any(v)for v in K):F0.append(K)
  R=basis(V0);rr=len(R)
  X=[tuple(reduce(v,R)for v in F1)for F1 in F0];X=[K for K in X if any(any(v)for v in K)]
  upper=rr+min(len(X),len(basis([q for W in X for q in W])))
  actual=upper
  if upper>=h-1:
   sym=sp.symbols(f'a:{s0}')
   for u in [tuple(1 for _ in N0),*[(1,)+tuple(rng.randint(-6,6)for _ in range(s0-1))for j0 in range(2)]]:
    H1=V0+[tuple(sum(v[j]*w for v,w in zip(R0,u))for j in range(h))for R0 in F0]
    W=basis(H1)
    if len(W)==h-1:
     S1=[]
     for x in H1:
      if len(basis(S1+[x]))>len(S1):S1.append(x)
     found=visit(S1,H,W);break
   if found:actual=h-1
   else:
    # Pairwise symbolic generators represent all sections on this exact zero-family stratum.
    Y0=sp.Matrix([[sum(t*v[j]for t,v in zip(sym,W))for j in range(h)]for W in X])
    actual=rr+DomainMatrix.from_Matrix(Y0).to_field().rank()
    if actual>=h-1:
     # Attainment at a rational point is guaranteed; continue selecting points
     # in the stratum rather than reporting a symbolic rank as a product.
     for z in range(400):
      u=[rng.randint(-50,50)for _ in N0]
      H1=V0+[tuple(sum(v[j]*w for v,w in zip(R0,u))for j in range(h))for R0 in F0]
      W=basis(H1)
      if len(W)==h-1:
       S1=[]
       for x in H1:
        if len(basis(S1+[x]))>len(S1):S1.append(x)
       found=visit(S1,H,W);break
     if found is None:ok=False;break
  ranks[actual]+=1;best=max(best,actual)
  if found:break
  for P0 in blocks:
   J0=basis(E+P0)
   if len(J0)<q and J0 not in seen:seen.add(J0);Q0.append(J0)
 print(a.axis,H,'target',d0,'families',len(L),'flats',len(seen),'upper/generic rank spectrum',dict(ranks),
       'complete',ok,'witness',found,flush=True)
 out.append(dict(anchors=H,target=d0,flats=len(seen),spectrum=ranks,complete=ok,found=found))
 if found or not ok:break
complete=found is None and len(out)==sum(len(H)>1 for H in G.values())and all(r.get('complete',True)for r in out)
with open(f'FMM-A877-rational-all-families-hyperplane-free{a.axis}.json','x')as f:
 json.dump(dict(axis=a.axis,flags=flags,result=out,full_rank312=found,complete_no_witness=complete),f,indent=2);f.write('\n')
print('TOTAL',a.axis,'components',len(out),'flags',flags,'complete',complete,'exact witness',found,flush=True)
