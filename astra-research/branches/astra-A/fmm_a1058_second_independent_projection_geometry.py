"""Recompute the projected rank and saturation geometry from physical slot records."""
import argparse,collections,itertools,json,math
from pathlib import Path
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--tag',required=True);a=p.parse_args()
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
E=json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))[1]
C=json.load(open('FMM-A1002-projection-koszul-cuts-e3-offset0.json'))[1]
H=json.load(open('FMM-A1047-joint-projected-saturation-cover-offset1.json'))[0]
for fname in Path('.').glob('FMM-A1052-transfer-geometry-*.json'):
    H['proofs'].extend(json.load(open(fname))[0]['proofs'])
assert E['helpers']==C['helpers']==H['helpers']
J=I+E['helpers'];A=[sp.Matrix([F[k][i]for i in J]) for k in 'uvw'];A=[x[:,list(x.rref()[1])]for x in A]
L=[tuple(x)for x in E['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
ids=[];mult=[]
for v in A[1].tolist():
    g=math.gcd(*v)*(1 if next(x for x in v if x)>0 else -1)
    ids.append(S[tuple(int(x)//g for x in v)]);mult.append(g)
F1=[];FC=[]
def matmod(A,p):return flint.nmod_mat((A%p).tolist(),p)
for z in E['cuts']:
    D=dict(zip(z['J'],z['y']))
    c=[D.get(j,0)for j in range(n)];h=[g*c[j]for g,j in zip(mult,ids)]
    assert sp.Matrix(L).gauss_jordan_solve(sp.Matrix(c))[0].rows==A[1].cols
    X=A[0].T*sp.Matrix.diag(*h)*A[2];F1.append(np.array(X.tolist(),dtype=np.int64));FC.append(c)
def Koszul(Z,p):
    d,b,c=Z.shape
    L=list(itertools.combinations(range(d),p));M=list(itertools.combinations(range(d),p+1));S={g:i for i,g in enumerate(M)}
    A=np.zeros((len(M)*b,len(L)*c),dtype=np.int64)
    for i,j in enumerate(L):
        for k in range(d):
            if k in j:continue
            u=S[tuple(sorted((*j,k)))];s=-1 if sum(t<k for t in j)&1 else 1
            A[u*b:(u+1)*b,i*c:(i+1)*c]=s*Z[k]
    return A,math.comb(d-1,p)
fallback=0
for z in C['cuts']:
    J=z['J'];W=np.array([F1[k]for k in J],dtype=np.int64)
    assert z['sup']==sorted(set(i for k in J for i,c in enumerate(FC[k])if c))
    if z['method'].startswith('flatten'):
        k=int(z['method'][7:]);A0=np.moveaxis(W,k,0).reshape(W.shape[k],-1);q=1
    else:A0,q=Koszul(W,int(z['method'][6:]))
    r=matmod(A0,103).rank()
    if (r+q-1)//q<z['rank']:
        r=flint.fmpz_mat(A0.tolist()).rank();fallback+=1
    assert (r+q-1)//q>=z['rank']
cache={};num=0
for p in H['proofs']:
    side=p['side'];j=p['group'];m=p['profile'];N=[]
    for i in p['tight']:
        k=(i,side)
        if k not in cache:
            z=C['cuts'][i];W0=np.hstack([F1[t]if side==0 else F1[t].T for t in z['J']])
            X=flint.fmpz_mat(W0.T.tolist());K,l=X.nullspace()
            R=W0.shape[0]-l
            cache[k]=(R,[ [int(K[i,j])for i in range(K.nrows())]for j in range(l)])
        rank,R=cache[k];z=C['cuts'][i]
        assert rank==z['rank']==sum(m[h]for h in z['sup'])+3
        assert j==n or j in z['sup']
        N.extend(R)
    r=flint.fmpz_mat(N).rank()
    dim=F1[0].shape[side]-r
    assert dim<=p['dimension_upper']<(3 if j==n else m[j]);num+=1
rec=dict(helpers=E['helpers'],projected_rank_witnesses=len(C['cuts']),exact_rank_fallbacks=fallback,
         independently_checked_saturation_clauses=num)
with Path(f'FMM-A1040-independent-projection-geometry-{a.tag}.json').open('x')as file:
    json.dump(rec,file,indent=2);file.write('\n')
print(rec,flush=True)
