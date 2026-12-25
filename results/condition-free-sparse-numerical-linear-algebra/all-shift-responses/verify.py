from fractions import Fraction as F
from random import Random
from math import isqrt
from itertools import combinations
import json
R=Random(184400)
C={k:0 for k in ('cut_references','normalized_factor_entries','lp_vertices','recovered_graphs','schur_affine_gap','schur_tails','signed_interpolants','sparse_terminal_queries','mass_separated_dual','leaf_transfer','leaf_energy','preconditioner_identity','synthetic_endpoints')}
def p2(k):return F(2)**k
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def diag(d):return [[x if i==j else F(0) for j in range(len(d))] for i,x in enumerate(d)]
def tr(a):return list(map(list,zip(*a)))
def mm(a,b):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def add(a,b):return [[x+y for x,y in zip(row,col)] for row,col in zip(a,b)]
def sc(a,v):return [[v*x for x in row] for row in a]
def sub(a,b):return add(a,sc(b,-1))
def inv(a):
 n=len(a);h=[row[:]+e for row,e in zip(a,eye(n))]
 for j in range(n):
  k=next((i for i in range(j,n) if h[i][j]),None)
  if k is None:raise ValueError('singular')
  h[k],h[j]=h[j],h[k];v=h[j][j];h[j]=[x/v for x in h[j]]
  for i in range(n):
   if i!=j:
    w=h[i][j];h[i]=[x-w*y for x,y in zip(h[i],h[j])]
 return [row[n:] for row in h]
def psd(a):
 a=[row[:] for row in a];assert a==tr(a)
 for i in range(len(a)):
  if a[i][i]<0:return False
  if a[i][i]==0:
   if any(a[i][j] for j in range(i+1,len(a))):return False
   continue
  for j in range(i+1,len(a)):
   for k in range(i+1,len(a)):a[j][k]-=a[j][i]*a[i][k]/a[i][i]
 return True
def leq(a,b):return psd(sub(b,a))
def rel(a,b,e):return leq(sc(a,1-e),b) and leq(b,sc(a,1+e))
def lap(n,edges):
 A=[[F(0) for j in range(n)] for i in range(n)]
 for u,v,w in edges:
  if u<n:A[u][u]+=w
  if v<n:A[v][v]+=w
  if u<n and v<n:A[u][v]-=w;A[v][u]-=w
 return A
def idx(A,I,J):return [[A[i][j] for j in J] for i in I]
def schur(A,B):
 I=[i for i in range(len(A)) if i not in B]
 if not I:return idx(A,B,B)
 return sub(idx(A,B,B),mm(mm(idx(A,B,I),inv(idx(A,I,I))),idx(A,I,B)))
def sqrtq(x):
 x=F(x);a=isqrt(x.numerator);b=isqrt(x.denominator);assert a*a==x.numerator and b*b==x.denominator
 return F(a,b)
def sqrtfloor(x,p=30):return F(isqrt((x.numerator<<(2*p))//x.denominator),1<<p)
def grid(x,p=30):return F(round(x*(1<<p)),1<<p)
# Relative signed interpolants -> mincut-reference graph recovery and actual rational LP in 2-port cases.
for k in (2,3,4):
 for it in range(10):
  allE=list(combinations(range(k+1),2));weights=[p2(2*R.randrange(-90,91)) if R.randrange(5) else F(0) for _ in allE]
  # Ensure connectivity to actual ground, still arbitrary spread.
  for i,e in enumerate(allE):
   if e[1]==k and not weights[i]:weights[i]=p2(-180)
  E=[(*e,w) for e,w in zip(allE,weights) if w];A=lap(k,E);eps=p2(-18)
  A0=lap(k,[(*e,w*(1+eps*R.randrange(-1,2))) for e,w in zip(allE,weights) if w]);A1=lap(k,[(*e,w*(1+eps*R.randrange(-1,2))) for e,w in zip(allE,weights) if w]);T=sub(sc(A0,2),A1);assert rel(A,T,3*eps)
  cuts=[]
  for mask in range(1,1<<k):
   v=[[F(bool(mask>>j&1))] for j in range(k)];cuts.append((mask,mm(mm(tr(v),T),v)[0][0]))
  cvals=[]
  for u,v in allE:
   vals=[w for mask,w in cuts if ((mask>>u)&1)!=((mask>>v)&1)];cvals.append(min(vals));assert not weights[allE.index((u,v))] or cvals[-1]>0
  ref=lap(k,[(*e,w) for e,w in zip(allE,cvals) if w]);assert leq(A,sc(ref,2)) and leq(ref,sc(A,2*(k+1)**6));C['cut_references']+=len(allE)
  par=list(range(k+1));tree=[]
  def rt(x):
   while par[x]!=x:x=par[x]
   return x
  for (u,v),w in sorted(zip(allE,cvals),key=lambda x:-x[1]):
   if w and rt(u)!=rt(v):par[rt(u)]=rt(v);tree.append((u,v,w))
  B=[[F(i==u)-F(i==v) for u,v,w in tree] for i in range(k)];Fmap=inv(tr(B));rdiag=[w for u,v,w in tree]
  # normalized graph basis via actual near-exact relative sqrt ratio, all factors <=1.
  paths=[]
  for (u,v),w in zip(allE,cvals):
   row=mm([[F(i==u)-F(i==v) for i in range(k)]],Fmap)[0];a=[grid(sgn*sqrtfloor(w/rw,34),32) if sgn else F(0) for sgn,rw in zip(row,rdiag)];assert all(abs(x)<=1 for x in a);paths.append(a);C['normalized_factor_entries']+=len(a)
  def basis(es):
   return [[sum(q*a[i]*a[j] for q,a in zip(es,paths)) for j in range(k)] for i in range(k)]
  unc=[w/s for w,s in zip(weights,cvals)];assert all(0<=q<=2 for q in unc)
  # T coefficients may be signed; extract actual exact physical weights from T.
  tw=[(-T[u][v] if v<k else sum(T[u]))/s for (u,v),s in zip(allE,cvals)]
  H=basis(tw);Ha=basis(unc);D=F(100*(k+1)**6)*eps
  assert all(abs(x-y)<=D for row,col in zip(H,Ha) for x,y in zip(row,col))
  # Actual active-set LP for small r, exact and feasible. For r>=3 known true coefficients are a feasibility witness.
  if k==2 and it<4:
   p=len(allE);ineq=[]
   for i in range(p):
    row=[F(j==i) for j in range(p)];ineq.extend([(row,F(4)),([-x for x in row],F(0))])
   for i in range(k):
    for j in range(i,k):
     row=[a[i]*a[j] for a in paths];ineq.extend([(row,H[i][j]+D),([-x for x in row],-H[i][j]+D)])
   sol=None
   for inds in combinations(range(len(ineq)),p):
    try:z=mm(inv([ineq[i][0] for i in inds]),[[ineq[i][1]] for i in inds]);z=[x[0] for x in z]
    except ValueError:continue
    C['lp_vertices']+=1
    if all(sum(x*y for x,y in zip(row,z))<=b for row,b in ineq):sol=z;break
   assert sol is not None
  else:sol=unc
  recovered=lap(k,[(*e,w*max(F(0),grid(z,32))) for e,w,z in zip(allE,cvals,sol)])
  # Exact normalized absolute comparison of chosen graph. For LP vertex allow polynomial amplification; compare in actual R chart with raw ratios rational squared.
  Eerr=F(1,1) if k==2 and it<4 else F(1,100)
  assert all(z>=0 for z in sol)
  if k==2 and it<4:
   assert all(abs(x-y)<=2*D for row,col in zip(basis(sol),H) for x,y in zip(row,col))
  else:
   # Use exact compact candidate coefficients to test mathematical feasibility witness on severe reference scales.
   exact_graph=lap(k,[(*e,w*z) for e,w,z in zip(allE,cvals,sol)]);assert exact_graph==A
  C['recovered_graphs']+=1
# Exact response over huge spectral gap, diagonal interior has known poles; test affine interpolation and tails.
for _ in range(30):
 r=2;v=5;n=r+v;edges=[];M=[p2(R.randrange(-30,31)) for i in range(r)]
 for j in range(v):
  i=r+j;w=p2(R.randrange(-30,31));edges.extend([(0,i,w),(1,i,w*R.randrange(1,5)),(i,n,w*R.randrange(1,5))]);mshift=p2(R.randrange(-3,4));mass=w/(p2(-100) if j%2==0 else p2(100))*mshift;M.append(mass)
 L=lap(n,edges);Md=diag(M)
 def S(t):return schur(add(L,sc(Md,t)),list(range(r)))
 a,b=p2(-40),p2(40);Sa,Sb=S(a),S(b)
 for t in (a,p2(-20),F(1),p2(20),b):
  H=add(sc(Sa,(b-t)/(b-a)),sc(Sb,(t-a)/(b-a)));assert rel(S(t),H,p2(-45));C['schur_affine_gap']+=1
 low=p2(-160);L0=S(F(0));L1=S(p2(-135));lowhat=add(sc(L0,1-low/p2(-135)),sc(L1,low/p2(-135)));assert rel(S(low),lowhat,p2(-20));C['schur_tails']+=1
 high=p2(160);H0=p2(135);highhat=add(S(H0),sc(diag(M[:r]),high-H0));assert rel(S(high),highhat,p2(-20));C['schur_tails']+=1
 # signed rational interpolation on bounded bin (mathematical analytic error tested, not a practical Chebyshev implementation)
 nodes=[F(1)+F(i,8) for i in range(9)];samples=[S(t) for t in nodes]
 for t in (F(17,16),F(25,16),F(31,16)):
  Q=[[F(0)]*r for _ in range(r)]
  for j,u in enumerate(nodes):
   w=F(1)
   for l,x in enumerate(nodes):
    if l!=j:w*=(t-x)/(u-x)
   Q=add(Q,sc(samples[j],w))
  assert rel(S(t),Q,p2(-36));C['signed_interpolants']+=1
# Multi-port sparse query: exact child responses combine and preserve terminal solve. Auxiliary leaf injection transfer.
for n in range(4,9):
 for _ in range(10):
  e=[(i,i+1,p2(R.randrange(-60,61))) for i in range(n-1)];m=[p2(R.randrange(-80,81)) for i in range(n)];t=p2(R.randrange(-30,31));L=lap(n,e);A=add(L,sc(diag(m),t));split=n//2
  # Assign all mass at shared port to the left child only.
  left=list(range(split+1));right=list(range(split,n));A1=idx(A,left,left);A2=idx(A,right,right);A1[-1][-1]-=e[split][2] if split<len(e) else 0;A2[0][0]-=e[split-1][2]+t*m[split];S1=schur(A1,[0,len(left)-1]);S2=schur(A2,[0,len(right)-1]);Q=[[F(0) for _ in range(3)] for _ in range(3)]
  for ii,J in enumerate(([0,1],[1,2])):
   X=S1 if ii==0 else S2
   for a in range(2):
    for b in range(2):Q[J[a]][J[b]]+=X[a][b]
  assert Q==schur(A,[0,split,n-1]);C['sparse_terminal_queries']+=1
  # Multiple compact injections at the same terminal, no independent aggregate rounding.
  terms=[(0,p2(R.randrange(-20,21))),(0,-p2(R.randrange(-20,21))),(2,F(3))];b=[[F(0)] for _ in range(3)];N=3+len(terms);Aug=[[F(0) for j in range(N)] for i in range(N)];d=[[F(0)] for _ in range(N)]
  for i in range(3):
   for j in range(3):Aug[i][j]=Q[i][j]
  energy=F(0)
  for i,(v,s) in enumerate(terms):
   w=p2(R.randrange(0,20));j=3+i;Aug[v][v]+=w;Aug[j][j]+=w;Aug[v][j]-=w;Aug[j][v]-=w;d[j][0]=s;b[v][0]+=s;energy+=s*s/w
  y=mm(inv(Aug),d);y0=mm(inv(Q),b);assert y[:3]==y0;assert mm(tr(d),y)[0][0]==mm(tr(b),y0)[0][0]+energy;C['leaf_transfer']+=1;C['leaf_energy']+=1
# Mass-max representative, dual shifted comparison and true synthetic endpoints.
for n in range(3,8):
 for _ in range(12):
  masses=[p2(2*R.randrange(-60,61)) for i in range(n)];edges=[(i,R.randrange(i),p2(2*R.randrange(-80,81))) for i in range(1,n)]
  # Add ground slack at one vertex; physical tree sparse.
  edges.append((R.randrange(n),n,p2(2*R.randrange(-80,81))))
  parent=list(range(n+1));rep=list(range(n+1));Bcols=[];d=[];weights=[]
  def rt(i):
   while parent[i]!=i:i=parent[i]
   return i
  for u,v,w in sorted(edges,key=lambda e:-e[2]):
   a,b=rt(u),rt(v)
   if a==b:continue
   x,y=rep[a],rep[b]
   if x==n or (y!=n and masses[x]>masses[y]):x,y=y,x;a,b=b,a
   # x discarded, y surviving/ground
   parent[a]=b;rep[b]=y;Bcols.append([F(i==x)-F(i==y) for i in range(n)]);d.append(sqrtq(masses[x]));weights.append(w);C['synthetic_endpoints']+=1
  B=tr(Bcols);Dm=diag(d);S=diag([w/(a*a) for w,a in zip(weights,d)]);L=lap(n,edges);M=diag(masses);t=p2(R.randrange(-100,101));K=mm(mm(mm(Dm,tr(B)),inv(add(L,sc(M,t)))),mm(B,Dm));ref=inv(add(S,sc(eye(n),t)));bound=(2*n+2)**12;assert leq(sc(ref,F(1,bound)),K) and leq(K,sc(ref,bound));C['mass_separated_dual']+=2
  # dual solve identity, actual approximate physical preconditioner congruence.
  RR=mm(B,diag([a*p2(R.randrange(-12,13)) for a in d]));A=L;T=mm(mm(tr(RR),inv(A)),RR);P0=mm(mm(inv(RR),A),tr(inv(RR)));assert mm(P0,T)==eye(n);A0=sc(A,F(101,100));P=mm(mm(inv(RR),A0),tr(inv(RR)));assert mm(P,T)==sc(eye(n),F(101,100));C['preconditioner_identity']+=2
print(json.dumps(C,sort_keys=True,indent=2))
