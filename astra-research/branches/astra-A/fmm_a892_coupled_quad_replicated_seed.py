"""Replicate one exact canonical ⟨3,2,3⟩ algorithm into the four tied cells."""
import argparse,collections,itertools,json,math
from pathlib import Path
import sympy as sp
p=argparse.ArgumentParser();p.add_argument('source',type=int,default=0,nargs='?');a=p.parse_args()
def mat(x):return sp.Matrix(x).applyfunc(sp.Rational)
D=json.load(open('FMM-A884-verify-five-outer-cell-algebras.json'))['results']
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
G=json.load(open('FMM-A891-coupled-quad-cell-algebra.json'))
I=G['cells']; assert a.source in I
P=dict(zip(I,map(mat,G['canonical_slice_maps'])))
T=list(zip(*(F[k] for k in 'uvw')))
def lift_project(i,k):
    d=D[i];s='uvw'[k]; J=d['pivot_coordinates'][k]
    M=sp.Matrix([F[s][t]for t in d['slots']]).T
    X=M[list(J),:];K=X.rref()[1]
    E=M[:,list(K)]*X[:,list(K)].inv()
    assert E*X==M
    return E,J
def forward(i):
    B=mat(D[i]['certificate']['similarity'])
    N=mat(D[i]['certificate']['left_normalizer'])
    return (B.inv()*N,B.T)
def truth(T):
    A=collections.Counter()
    for Z in T:
        S=[[(i,x)for i,x in enumerate(v)if x]for v in Z]
        for (i,u),(j,v),(k,w) in itertools.product(*S):A[i,j,k]+=u*v*w
    return {i:x for i,x in A.items() if x}
def fulltest(T):
    assert truth(T)=={(7*i+k,9*k+j,7*j+i):1 for i,k,j in itertools.product(range(7),range(7),range(9))}
def serial(T):
    return {s:[[str(x) for x in v]for v in A]for s,A in zip('uvw',zip(*T))}
src=a.source;X=P[src];J=list(X.rref()[1]);V=X[:,J].T.inv();U,W=forward(src)
J0=D[src]['pivot_coordinates'][0];J2=D[src]['pivot_coordinates'][2]
L=[]
for t in D[src]['slots']:
    u=U*sp.Matrix([F['u'][t][j]for j in J0])
    v=V*sp.Matrix([F['v'][t][j]for j in J])
    w=W*sp.Matrix([F['w'][t][j]for j in J2])
    assert X.T*v==sp.Matrix(F['v'][t])
    L.append((u,v,w))
Z={(3*r+i,3*i+j,3*r+j):1 for r,i,j in itertools.product(range(2),range(3),range(3))}
assert truth(L)==Z
G=[];S=[]
for i in I:
    A,B=forward(i)
    E,_=lift_project(i,0);H,_=lift_project(i,2)
    U=E*A.inv();W=H*B.inv();V=P[i].T
    G.append([U,V,W])
    V0=[(U*u,V*v,W*w)for u,v,w in L]
    K=D[i]['slots']
    assert truth(V0)==truth([T[k]for k in K])
    for k,Y in zip(K,V0):T[k]=Y
fulltest(T)
def den(A):return math.lcm(*(int(sp.denom(x))for x in A))
print('source',src,'cell numbers',I,'exact products',len(T),'max denominator lcm',max(den(v)for t in T for v in t))
for fn,obj in [(f'FMM-A892-quad-common-seed{src}-local-model.json',
                dict(cells=I,template=serial(L),maps=[[[[str(x)for x in M.row(i)]for i in range(M.rows)]for M in p]for p in G])),
               (f'FMM-A892-quad-common-seed{src}-full313.json',dict(n=F['n'],m=313,**serial(T)))]:
    with Path(fn).open('x')as f:json.dump(obj,f,separators=(',',':'));f.write('\n')
