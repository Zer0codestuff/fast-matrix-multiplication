"""Finite binary diagnostic in each of the 20-dimensional pair-quotient bridge charts."""
import argparse,collections,itertools,json,math,random,time
from pathlib import Path
import numpy as np
import sympy as sp
from flint import fmpz_mat,nmod_mat
ap=argparse.ArgumentParser()
ap.add_argument('stage',choices=('export','inspect'))
ap.add_argument('--tag',default='p0')
ap.add_argument('--case',type=int,required=True)
ap.add_argument('--seconds',type=int,default=10)
args=ap.parse_args()
A=(json.load(open('FMM-A1203-four-exterior-two-quotient-pure-quartics-c0.json'))+
   json.load(open('FMM-A1203-four-exterior-two-quotient-pure-quartics-c12.json')))[args.case]
assert A['case']==args.case
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
def rq(X):return sp.Matrix(X).applyfunc(sp.Rational)
def mb(V):return sum(1<<j for j,t in enumerate(V)if int(t)&1)
def bits(x):
    while x:
        a=x&-x;yield a.bit_length()-1;x^=a
E=sp.Matrix(G['lattice_basis']).T
C=rq(A['gauge'])
assert C.cols==20
def sat(V):
    V=[list(map(int,x))for x in V]
    while nmod_mat(V,2).rank()<len(V):
        N,k=nmod_mat(V,2).transpose().nullspace();assert k
        J=[j for j in range(len(V))if int(N[j,0])]
        rt=tuple(sum(V[j][w]for j in J)for w in range(len(V[0])))
        assert any(rt)and not any(x%2 for x in rt)
        V[J[-1]]=[x//2 for x in rt]
    return V
def prim(x):
    D=math.lcm(*(int(t.q)for t in x));u=[int(t*D)for t in x]
    g=math.gcd(*u);assert g
    return tuple(v//g for v in u)
C1=sp.Matrix(sat([prim(x)for x in C.T.tolist()])).T
B=E*C1
H=sp.diag(*map(sp.Rational,A['amp']))*C.gauss_jordan_solve(C1)[0][-2:,:]
assert H.rank()==2
V=sp.Matrix([prim(x)for x in H.tolist()])
assert V.rank()==2
stem=f'FMM-A1204-case{args.case}'
if args.stage=='export':
    with Path(stem+'-binary-input.txt').open('x')as file:
        print(20,15,11,file=file)
        for t in B.T.tolist():print(*[mb(t[11*i:11*(i+1)])for i in range(15)],file=file)
    exit()
start=time.monotonic();rng=random.Random(938812)
X=np.array(B.T.tolist(),dtype=np.int64)
V0=np.array(V.tolist(),dtype=np.int64)
BM=[];counts=collections.Counter();known={}
for row in open(stem+'-binary-raw.txt'):
    b,k=map(int,row.split());I=list(bits(b))
    h=tuple(sum(int(V[j,i])for i in I)%2 for j in range(2))
    BM.append((b,k,h));counts[k,h]+=1
print('binary',args.case,sorted(counts.items()),flush=True)
def matrix_rank(y):return fmpz_mat(y.reshape(15,11).tolist()).rank()
def signed(b):
    ls=list(bits(b))
    z=np.zeros(X.shape[0],dtype=np.int64);z[ls[0]]=1
    w=len(ls)-1
    V=range(1<<w) if w<7 else rng.sample(range(1<<w),128)
    for k in V:
        for i,j in enumerate(ls[1:]):z[j]=1-2*(k>>i&1)
        yield z
def try0(v):
    h=V0@v
    if not any(h):return
    y=v@X
    r=matrix_rank(y)
    if r>3:return
    g=math.gcd(*map(int,v))
    if next(int(q)for q in v if q)<0:g=-g
    v=tuple(int(x)//g for x in v)
    key=prim(list((H*sp.Matrix(v))))
    if next(x for x in key if x)<0:key=tuple(-x for x in key)
    known.setdefault(key,{})[v]=r
for b,k,h in sorted(BM,key=lambda x:(x[2]==(0,0),x[0].bit_count(),x[0])):
    if time.monotonic()-start>args.seconds:break
    for v in signed(b):try0(v)
print('exact rational slopes',args.case,[(h,collections.Counter(dd.values()))for h,dd in sorted(known.items())],flush=True)
with Path(stem+f'-binary-and-signed-{args.tag}.json').open('x')as file:
    json.dump(dict(matrix_basis=B.T.tolist(),physical_projection=[[str(x)for x in r]for r in H.tolist()],
                   binary=BM,exact=[[list(h),list(vals.items())]for h,vals in sorted(known.items())]),
              file,default=int,separators=(',',':'));file.write('\n')
