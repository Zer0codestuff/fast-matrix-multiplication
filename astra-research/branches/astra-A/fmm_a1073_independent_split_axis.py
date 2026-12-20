"""Recompute the fully split projection from original physical slots."""
import argparse,collections,glob,itertools,json,math
from pathlib import Path
import sympy as sp
p=argparse.ArgumentParser();p.add_argument('--tag',required=True);a=p.parse_args()
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
D={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C=json.load(open('FMM-A1069-second-two-invisible-subcharts.json'))
H=json.load(open('FMM-A1070-second-split-axis-removals-base.json'))
def key(r):return tuple(r['helpers']),tuple(r['profile']),tuple(r['visible_distribution']),r.get('subchart')
P={}
for f in glob.glob('FMM-A1020-fast-joint-middle-direction-corrected-invisible.json'):
 for z in json.load(open(f)):
    if z.get('subchart') is not None and (z['proof'] or key(z)not in P):P[key(z)]=z
V={key(z):z for z in json.load(open('FMM-A1037-independent-corrected-invisible-first.json'))if z['verified']}
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def run(E,H):
    m=E['profile'];h=E['helpers'];I0=I+h;W=D[tuple(h)];L=W['lines'];n=len(L)
    T0=[sp.Matrix([F[k][i]for i in I0])for k in 'uvw'];T0=[B[:,list(B.rref()[1])]for B in T0]
    A={int(j):[read(B[0]),sp.Matrix(L[int(j)]),read(B[1])]for j,B in E['native_bases'].items()}
    for j,B in enumerate(E['external_bases']):A[n+j]=list(map(read,B))
    Z=P.get(key(E))
    if Z:
        if Z['proof'] is not None:return dict(verified=True,reason='already independently eliminated')if V.get(key(E)) else dict(verified=False,reason='needs prereq proof')
        if not V.get(key(E))or V[key(E)]['reason']!='verified-spaces':return dict(verified=False,reason='needs independent confinement')
        R={int(j):list(map(read,x))for j,x in Z['final'].items()}
        assert all(B.row_join(C).rank()==B.cols==C.cols for j in A for B,C in zip(A[j],R[j]))
        A=R
    P0=list(map(read,H['projections']));S=[j for j,T in A.items()if all(any(B*W)for B,W in zip(P0,T))]
    assert S==H['active']
    N=[sum(m[j]if j<n else 1 for j in S),len(S),sum(m[j]if j<n else 1 for j in S)]
    assert N==H['capacities']
    T=[A*B.T for A,B in zip(T0,P0)]
    R=[]
    for k in range(3):
        i,j=[x for x in range(3)if x!=k]
        Z=sp.zeros(T[k].cols,T[i].cols*T[j].cols)
        for t in range(len(I0)):Z+=T[k][t,:].T*sp.kronecker_product(T[i][t,:],T[j][t,:])
        R.append(Z.rank())
    assert all(r>=d for r,d in zip(R,H['ranks_lower']))and any(r>c for r,c in zip(R,N))
    return dict(verified=True,reason='independent ranks',ranks=R,capacities=N)
out=[]
for E in C:
    J=next((x for x in H if key(x)==key(E)and x.get('proof')),None)
    if J is None:continue
    V0=run(E,J['proof']);print(E['helpers'],E['profile'],E['visible_distribution'],V0,flush=True)
    out.append(dict(helpers=E['helpers'],profile=E['profile'],visible_distribution=E['visible_distribution'],subchart=E['subchart'],**V0))
with Path(f'FMM-A1073-second-independent-split-axis-{a.tag}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),sum(x['verified']for x in out),flush=True)
