"""Quotient occupation for exact rank<=2 binary matrices in L / 2L."""
import argparse,collections,json,math
from pathlib import Path
import sympy as sp
from flint import nmod_mat
P=argparse.ArgumentParser()
P.add_argument('stage',choices=('export','inspect'))
a=P.parse_args()
F=json.load(open('FMM-A1173-complete-rational-segre-family-arrangement.json'))
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
A=json.load(open('FMM-A1175-independent-disjoint-segre-family-cut-certificate.json'))
d,e=15,11
L=G['lattice_basis']; n=len(L)
def msk(x):return sum(1<<j for j,t in enumerate(x) if int(t)&1)
def bts(x):
    while x:
        z=x&-x;yield z.bit_length()-1;x^=z
if a.stage=='export':
    with Path('FMM-A1176-binary-rank2-input.txt').open('x')as f:
        print(n,d,e,file=f)
        for z in L:print(*[msk(z[i*e:(i+1)*e])for i in range(d)],file=f)
    exit()
def cols(V,k):return sp.Matrix.hstack(*V)if V else sp.zeros(k,0)
def dy(u,v):return(sp.Matrix(u)*sp.Matrix(v).T).reshape(d*e,1)
E=sp.Matrix(L).T
assert E.cols==n and E.rref()[1]==tuple(range(n))
# An odd minor exists; exact coordinate inverse is sufficient for all family atoms.
I=list(E.T.rref()[1]);Z=E[I,:].inv()
D=[cols([dy(u,v)if k==0 else dy(v,u)for v in V],d*e)for k,u,V in F['families']]
D += [dy(u,v)for u,v in F['isolated']]
P=[Z*X[I,:]for X in D]
assert all(E*X==Y for X,Y in zip(P,D))
Qs=[]
def sv(W):
    R=[]
    for f in W:
        f=sp.Matrix(f)
        k=math.lcm(*(int(y.q)for y in f));r=[int(y*k)for y in f]
        gg=math.gcd(*r);R.append([x//gg for x in r])
    # Make the quotient test primitive over Z2, not only rowwise primitive.
    while nmod_mat(R,2).rank()<len(R):
        M=nmod_mat(R,2).transpose();U,j=M.nullspace();assert j
        i=[x for x in range(len(R))if int(U[x,0])]
        rr=[sum(R[x][t]for x in i)for t in range(n)]
        assert all(not x%2 for x in rr)and any(rr)
        R[i[-1]]=[x//2 for x in rr]
    return R
for a in A['partition_cuts']:
    I=a['families']
    M=cols([P[i]for i in range(len(P))if i not in I],n)
    N=sv(M.T.nullspace())
    assert len(N)==a['demand'] and sp.Matrix(N)*M==sp.zeros(len(N),M.cols)
    Qs.append(N)
Q=[[msk(r)for r in W]for W in Qs]
H=[]
C=collections.Counter()
pair_counts=collections.Counter()
assert n==23
for row in open('FMM-A1176-binary-rank2-raw.txt'):
    z,r=map(int,row.split())
    x=[0]*d
    for j in bts(z):
        for i in range(d):x[i]^=msk(L[j][i*e:(i+1)*e])
    assert nmod_mat([[p>>j&1 for j in range(e)]for p in x],2).rank()==r
    J=[i for i,f in enumerate(Q)if any((z&q).bit_count()%2 for q in f)]
    C[r,len(J)]+=1
    if len(J)>=3:H.append([z,r,J])
    if len(J)<=2:pair_counts[tuple(J)]+=1
print('rank and occupation',sorted(C.items()),'high',len(H),flush=True)
with Path('FMM-A1176-binary-rank2-quotient-occupation.json').open('x')as f:
    json.dump(dict(Lrank=n,count=[[list(k),v]for k,v in sorted(C.items())],quotient_functionals=Qs,
                   high=H),f,separators=(',',':'));f.write('\n')
