"""Exact modular Koszul minors give characteristic-zero lower bounds."""
import argparse,collections,itertools,json,math,random,time
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=45);p.add_argument('--samples',type=int,default=35);a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A787-unrestricted-active-14-rank.json'))['component']
Z0=[];piv=[]
for k in 'uvw':
 M=sp.Matrix([O[k][i]for i in I]);_,C=M.rref()
 Z0.append([[int(O[k][i][j])for j in C]for i in I]);piv.append(C)
D=list(map(len,piv));T=list(zip(*Z0));deadline=time.monotonic()+a.seconds;rng=random.Random(92123)
P=[3,5,7,9,11];ranks=collections.Counter();best=0;record=None
def ksz(T,D,ax,W,d,m,p):
 b,c=[i for i in range(3)if i!=ax];y,z=D[b],D[c]
 K=[[0]*(y*z)for _ in range(d)]
 for X in T:
  k0=[sum(x*v for x,v in zip(row,X[ax]))%p for row in W]
  for i0,x in enumerate(k0):
   if not x:continue
   for j0,s in enumerate(X[b]):
    if not s:continue
    for l0,t in enumerate(X[c]):
     if t:K[i0][j0*z+l0]=(K[i0][j0*z+l0]+x*s*t)%p
 I0=[sum(1<<j for j in c)for c in itertools.combinations(range(d),m)]
 J0={sum(1<<j for j in c):i for i,c in enumerate(itertools.combinations(range(d),m+1))}
 n=len(I0)*y;m0=len(J0)*z
 A=[[0]*m0 for _ in range(n)]
 for k0,M in enumerate(I0):
  for i in range(d):
   if M>>i&1:continue
   u=J0[M|1<<i]*z
   sig=(-1 if (M&((1<<i)-1)).bit_count()%2 else 1)
   for j in range(y):A[k0*y+j][u:u+z]=[(sig*v)%p for v in K[i][j*z:(j+1)*z]]
 return flint.nmod_mat(A,p).rank()
for d in P:
 if time.monotonic()>deadline or best==14:break
 m=(d-1)//2
 for ax in range(3):
  if d>D[ax]:continue
  if time.monotonic()>deadline or best==14:break
  for p0 in [3,5,101,1009]:
   if time.monotonic()>deadline or best==14:break
   for j in range(a.samples):
    if time.monotonic()>deadline:break
    W=[[rng.randrange(p0)for k in range(D[ax])]for _ in range(d)]
    if not j:W=[[int(k==j0)for k in range(D[ax])]for j0 in range(d)]
    if flint.nmod_mat(W,p0).rank()!=d:continue
    r=ksz(T,D,ax,W,d,m,p0);den=math.comb(d-1,m);v=(r+den-1)//den
    ranks[(d,ax,p0,v)]+=1
    if v>best:
     best=v;record=dict(axis=ax,d=d,m=m,prime=p0,rank=r,rank_one_bound=den,linear_projection=W)
     print('best Q lower bound',best,record,flush=True)
     if best==14:break
print('RESULT Q rank >=',best,'out of upper14, trials',sum(ranks.values()),'best record',record,flush=True)
with open('FMM-A837-core-rational-koszul.json','x')as f:
 json.dump(dict(packet=I,pivot_coordinates=piv,dimension=D,rank_lb=best,certificate=record,trials=[[list(k),v]for k,v in sorted(ranks.items())]),f,indent=2);f.write('\n')
