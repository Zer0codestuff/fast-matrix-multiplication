"""Binary stratification of the exact 21-dimensional bridge direction space."""
import argparse,collections,json,math
from pathlib import Path
import sympy as sp
from flint import fmpz_mat,nmod_mat
ap=argparse.ArgumentParser()
ap.add_argument('stage', choices=('export','inspect'))
z=ap.parse_args()
A=json.load(open('FMM-A1178-rank2-bridge-exact-affine.json'))
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
def rq(X):return sp.Matrix(X).applyfunc(sp.Rational)
def mb(V):return sum(1<<j for j,t in enumerate(V)if int(t)&1)
def bits(x):
    while x:
        a=x&-x;yield a.bit_length()-1;x^=a
def null(U):
    A=sp.Matrix(U).T
    return nmod_mat(A.tolist(),2).nullspace()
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
    D=math.lcm(*(int(t.q)for t in x))
    s=[int(t*D)for t in x]
    g=math.gcd(*s)
    return [v//g for v in s]
E=sp.Matrix(G['lattice_basis']).T
P=rq(A['annihilator']);W=rq(A['right_hand'])
N=sp.Matrix.hstack(*W.T.nullspace()).T
C=sp.Matrix(sat([prim(x)for x in (N*P).nullspace()])).T
assert C.shape==(23,21)and (N*P)*C==sp.zeros(2,21)
B=E*C
v=rq(P*C)[-1,:]
key=prim(v)
assert any(x&1 for x in key)
if z.stage=='export':
    with Path('FMM-A1179-bridge-rank2-input.txt').open('x')as file:
        print(21,15,11,file=file)
        for t in B.T.tolist():print(*[mb(t[11*i:11*(i+1)])for i in range(15)],file=file)
    print('bridge parity',mb(key),flush=True)
    exit()
K=collections.Counter();R=[]
for row in open('FMM-A1179-bridge-rank2-raw.txt'):
    b,k=map(int,row.split());I=list(bits(b))
    m=[sum(int(B[j,i])for i in I) for j in range(B.rows)]
    p=[(sum(key[i]for i in I))%2,len(I)]
    r=int(fmpz_mat([m[11*j:11*(j+1)]for j in range(15)]).rank())
    assert k<=r
    K[k,p[0],r]+=1
    R.append(dict(coef=b,binary_rank=k,active_mod2=bool(p[0]),unit_seed_rank=r))
print('census',sorted(K.items()),flush=True)
with Path('FMM-A1179-bridge-rank2-residues.json').open('x')as f:
    json.dump(dict(bridge_basis=B.T.tolist(),K_in_L=C.T.tolist(),active=key,residues=R),f,
      default=int,separators=(',',':'));f.write('\n')
