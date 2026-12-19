"""Independent exact replay: modular sparse anchor pivots, rational solve for quotient,
column-value Newton interpolation, primitive gcd; includes t=±i rank stratification."""
import json,glob,itertools,math,collections
from flint import fmpq_mat,fmpz_mat,fmpq_poly,fmpz_poly
D=(49,63,63)
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
Q=json.load(open('FMM-A467-local-mm-core-physical-gauge-orbits.json'))
def sp(v):return [(i,x)for i,x in enumerate(v)if x]
def pivot(P):
 # A sparse finite-field forward reduction, separate from the exact Hermite quotient method.
 p=65521;K={}
 for V in P:
  W={i:x%p for i,x in V.items()if x%p}
  while W:
   i=min(W);x=W[i]
   if i not in K:
    inv=pow(x,-1,p);K[i]={j:inv*y%p for j,y in W.items()};break
   for j,y in K[i].items():
    z=(W.get(j,0)-x*y)%p
    if z:W[j]=z
    elif j in W:del W[j]
 return sorted(K)
def newton(values):
 L=fmpq_poly([0]);U=fmpq_poly([1]);n=0;fac=1
 while values:
  L+=U*(values[0]/fac)
  U*=fmpq_poly([-n,1])
  n+=1;fac*=n
  values=[b-a for a,b in zip(values,values[1:])]
 return L
def primitive(A):
 L=list(A.coeffs());d=math.lcm(*(int(x.denominator)for x in L));Z=[int(d*x)for x in L];g=math.gcd(*Z)
 return fmpz_poly([x//g for x in Z])if g else fmpz_poly()
def rangi(A):
 from sympy.polys.domains import QQ_I
 from sympy.polys.matrices import DomainMatrix
 def make(z):
  x,y=z
  return QQ_I(int(x.numerator),int(y.numerator)) / QQ_I(int(x.denominator))
 # Real and imaginary parts may have different denominators.
 def cv(z):
  x,y=z;d=math.lcm(int(x.denominator),int(y.denominator))
  return QQ_I(int(x*d),int(y*d))/QQ_I(d)
 return DomainMatrix([[cv(z)for z in r]for r in A],(len(A),len(A[0])),QQ_I).rank()
results=[]
for name in sorted(glob.glob('FMM-A689-exact-specialized-pair-span-block*.json')):
 F=json.load(open(name));B=F['block'];axis=F['axis'];a,b=[i for i in range(3)if i!=axis]
 K=set(Q['cores'][B]['slots'])
 X=[{i*D[b]+j:v*w for i,v in sp(O['uvw'[a]][k])for j,w in sp(O['uvw'[b]][k])}for k in range(313)if k not in K]
 P=pivot(X);assert len(P)==298
 raw=[]
 LL=[list(map(int,l.split()))[1:]for l in open(f'FMM-A687-multilayer-block{B}.txt')]
 for k in range(14):
  A=LL[3*k+a];B0=LL[3*k+b];C=collections.defaultdict(collections.Counter)
  for (e,i,p),(f,j,q)in itertools.product(zip(A[::3],A[1::3],A[2::3]),zip(B0[::3],B0[1::3],B0[2::3])):C[e+f][i*D[b]+j]+=p*q
  # The first computation discards zero extremes after quotienting, so retain every raw exponent.
  raw.append([C[i]for i in range(min(C),max(C)+1)])
 truth=[{}for _ in range(D[axis])]
 for i,k,j in itertools.product(range(7),range(7),range(9)):
  z=(7*i+k,9*k+j,7*j+i);truth[z[axis]][z[a]*D[b]+z[b]]=1
 observed=F['minors']
 rows=sorted(set(itertools.chain.from_iterable(M['coordinates']for M in observed)))
 if not F['obstruction_every_nonzero_specialization']:
  rows=sorted(set.union(set(rows),*(set(v)for U in raw for v in U),*(set(v)for v in truth)))
 idx={i:k for k,i in enumerate(rows)}
 P0=fmpq_mat([[V.get(i,0)for i in P]for V in X]);R0=fmpq_mat([[V.get(i,0)for i in rows]for V in X]);Y=P0.solve(R0);assert P0*Y==R0
 def img(V):
  t=fmpq_mat([[V.get(i,0)for i in rows]])-fmpq_mat([[V.get(i,0)for i in P]])*Y
  return [t[0,i]for i in range(len(rows))]
 dyn=[list(map(img,F))for F in raw];M=[]
 for A in dyn:
  while len(A)>1 and not any(A[-1]):A.pop()
  while len(A)>1 and not any(A[0]):A.pop(0)
  M.append([fmpq_poly([u[i]for u in A])for i in range(len(rows))])
 h=sum(len(A)-1 for A in dyn);slices=[img(V)for V in truth]
 gcd=fmpz_poly([0]);n=0
 for w in observed:
  j=w['target_slice'];z=[idx[r]for r in w['coordinates']]
  A=[[M[k][i]for k in range(14)]for i in z]
  W=newton([fmpq_mat([[p(t)for p in R]+[slices[j][i]]for R,i in zip(A,z)]).det()for t in range(h+1)])
  T=primitive(W);U=fmpz_poly(w['primitive_minor'])
  def strip(Z):
   a=list(Z.coeffs());return fmpz_poly(a[next(i for i,v in enumerate(a)if v):])
  assert strip(T) in (strip(U),-strip(U)),(B,axis,T,U)
  gcd=gcd.gcd(T);n+=1
  if len([v for v in gcd.coeffs()if v])==1:break
  # A single gcd with only t, +i, -i suffices if the latter both fail the direct rank comparison.
  s=next((k for k,v in enumerate(gcd.coeffs())if v),None)
  if not F['obstruction_every_nonzero_specialization'] and s is not None and gcd==fmpz_poly([0]*s+[1,0,1]):break
 assert n
 G=[(i,int(x))for i,x in enumerate(gcd.coeffs())if x];extra=None
 if len(G)>1:
  def cv(P):
   z=[sum(((-1)**(i//2))*v for i,v in enumerate(P.coeffs())if i%2==r)for r in (0,1)]
   from flint import fmpq
   return list(map(fmpq,z))
  C=[[cv(M[k][i])for k in range(14)]for i in range(len(rows))]
  E=[C[i]+[(t[i],t[i]*0)for t in slices]for i in range(len(rows))]
  extra=[rangi(C),rangi(E)]
  # Test directly with raw doubled Gaussian representation as a second way.
  def gauss(A):
   X=[]
   for V in A:
    X.append([w for x,y in V for w in (x,-y)]);X.append([w for x,y in V for w in (y,x)])
   z=fmpq_mat(X).rref()[1];assert z%2==0
   return z//2
  assert extra==[gauss(C),gauss(E)]
 print(B,axis,'minors replayed',n,'gcd',G,'ranks at i',extra,flush=True)
 results.append(dict(block=B,axis=axis,minors_replayed=n,gcd_nonzero=G,gaussian_pair_and_augmented_ranks=extra,
  impossible_over_complex=bool(len(G)==1 or (extra and extra[1]>extra[0]))))
with open('FMM-A690-specialized-pair-span-independent.json','x')as f:json.dump(results,f,indent=2);f.write('\n')
