"""Geometry-driven exact capacity clauses from families of projected flattenings."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=1)
p.add_argument('--seconds',type=int,default=75);p.add_argument('--models',type=int,default=1000);p.add_argument('--tag',default='');a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
def rk(A):
    return flint.nmod_mat((A%101).tolist(),101).rank()
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C0={tuple(z['helpers']):z for z in json.load(open('FMM-A1002-projection-koszul-cuts-e3-offset0.json'))}
H=json.load(open('FMM-A1003-joint-three-external-koszul-offset1.json'))
def run(E,H):
    D=E['cuts'];ax=E['axis'];u,v=[k for k in range(3)if k!=ax];T=compact(I+E['helpers'])
    L=[tuple(x)for x in E['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
    W=sp.Matrix(L);assert W.rank()==W.cols
    Z=np.zeros((n,len(T[0][u]),len(T[0][v])),dtype=np.int64)
    for t in T:
        v0=list(t[ax]);f=math.gcd(*v0)*(1 if next(x for x in v0 if x)>0 else -1)
        Z[S[tuple(x//f for x in v0)]]+=f*np.outer(t[u],t[v])
    X=[]
    for i,z in enumerate(D):X.append(sum((c*Z[j] for j,c in zip(z['J'],z['y'])),np.zeros(Z.shape[1:],dtype=np.int64)))
    C=C0[tuple(E['helpers'])]['cuts']
    # Preserve both flattenings of the same candidate projection if useful.
    dims=Z.shape[1:];A=[]
    for i,z in enumerate(C):
        J=z['J'];r=z['rank']
        for k in range(2):
            M=np.hstack([X[j]if k==0 else X[j].T for j in J])
            R=rk(M)
            if R<r:continue
            assert R==r
            N,K=flint.fmpz_mat(M.T.tolist()).nullspace()
            N=np.array([[int(N[i,j])%101 for i in range(dims[k])]for j in range(K)],dtype=np.int64).reshape(K,dims[k])
            A.append(dict(idx=i,side=k,N=N,rank=r,sup=z['sup']))
    A.sort(key=lambda t:(t['rank'],len(t['sup']),t['idx']))
    Y=[z3.Int('m'+str(i))for i in range(n)];S0=z3.Solver()
    S0.add(z3.Sum(*Y)==15,*[y>=0 for y in Y]);Q=[z3.Sum(*[Y[k]for k in z['sup']])for z in C]
    for q,z in zip(Q,C):S0.add(q>=z['rank']-3)
    # Resume exact projected and native-space constraints from the prior solver.
    G0=[z3.Sum(*[Y[i]for i in t['J']])for t in D]
    for h in H['excluded']:
        if h['reason'].startswith('projected-grassmann'):
            S0.add(z3.Or(*[G0[j]>=D[j]['rank']-d+1 for j,d in zip(h['cuts'],h['deficits'])]))
        elif h['reason']=='native-dimension':
            K=h['saturated']
            V=[G0[j]>=D[j]['rank']-2 for j in K]
            if h['group']<n:V.append(Y[h['group']]<=h['dimension'])
            S0.add(z3.Or(*V))
        elif h['reason']=='native-projection':
            t=h['test'];J=h['groups'];K=set(itertools.chain(*h['saturated']))
            V=[G0[j]>=D[j]['rank']-2 for j in K]
            U=G0[t]+(0 if n in J else 3)-z3.Sum(*[Y[j]for j in J if j<n])
            V.append(U>=D[t]['rank']-h['actual'])
            S0.add(z3.Or(*V))
        else:raise RuntimeError(h['reason'])
    # Reuse known independent projected-space proof clauses.
    MM=json.load(open('FMM-A1047-joint-projected-saturation-cover-offset1.json'))
    for E0 in MM:
        if E0['helpers']!=E['helpers']:continue
        for e0 in E0['proofs']:
            i=e0['group'];T0=e0['tight']
            J=[Q[j]>=C[j]['rank']-2 for j in T0]
            if i<n:J.append(Y[i]<=e0['dimension_upper'])
            S0.add(z3.Or(*J))
    # Generalize each independently proved visibility obstruction over
    # every native allocation supported within the old native span.
    P1={(tuple(v['helpers']),tuple(v['profile'])):v for v in json.load(open('FMM-A1010-outside-visibility-and-pencils-offset0.json'))}
    P2={(tuple(v['helpers']),tuple(v['profile'])):v for v in json.load(open('FMM-A1013-fast-invisible-exterior-offset0.json'))}
    VV={(tuple(v['helpers']),tuple(v['profile'])):v for v in json.load(open('FMM-A1014-independent-invisible-exterior-A1013.json'))if v['verified']}
    G1=[]
    for ih,m0 in VV:
        if list(ih)!=E['helpers']:continue
        h0=P1[ih,m0];z=P2[ih,m0]['proof'];b=P2[ih,m0]['remaining']
        F0=sp.Matrix.hstack(*[sp.Matrix(x).applyfunc(sp.Rational)for x in h0['quotient_functionals']]).T
        guard=[Y[i]>=1 for i,v in enumerate(L)if any(F0*sp.Matrix(v))]
        def mask(J):
            return sorted(set(itertools.chain(*[D[j]['J']for j in J])))
        for J in h0['independent_outside_axes'].values():
            U=mask(J);t=sum(m0[j]for j in U)
            guard.append(z3.Sum(*[Y[j]for j in U])>=t+1)
        if z['reason']=='projected-rank':
            U=mask(z['panel']);guard.append(z3.Sum(*[Y[j]for j in U])>=z['rank']-b)
        else:
            for t in z['records']:
                U=mask(t['panel']);c=sum(m0[j]for j in U)
                guard.append(z3.Sum(*[Y[j]for j in U])>=c+1)
        S0.add(z3.Or(*guard));G1.append(m0)
    # Exact profile exceptions independently certified at the subchart
    # level can be injected by a local cover checked before this solver.
    f=Path('FMM-A1031-verified-exterior-profile-blocks.json')
    probes=json.load(open(f))if f.exists()else []
    for z in probes:
        if z['helpers']==E['helpers']:S0.add(z3.Or(*[y!=t for y,t in zip(Y,z['profile'])]))
    for P0 in glob.glob('FMM-A1052-transfer-geometry-*.json'):
        for E0 in json.load(open(P0)):
            if E0['helpers']!=E['helpers']:continue
            for z in E0['proofs']:
                i=z['group'];T0=z['tight']
                J=[Q[j]>=C[j]['rank']-2 for j in T0]
                if i<n:J.append(Y[i]<=z['dimension_upper'])
                S0.add(z3.Or(*J))
    def lin(x):
        if z3.is_int_value(x):return {},x.as_long()
        if z3.is_const(x):return {int(str(x)[1:]):1},0
        k=x.decl().kind();K=x.children()
        if k in (z3.Z3_OP_ADD,z3.Z3_OP_SUB,z3.Z3_OP_UMINUS):
            L={};b=0
            for i,z in enumerate(K):
                c=-1 if k==z3.Z3_OP_UMINUS or k==z3.Z3_OP_SUB and i else 1
                A,d=lin(z);b+=c*d
                for j,v in A.items():L[j]=L.get(j,0)+c*v
            return {k:v for k,v in L.items()if v},b
        raise RuntimeError(x)
    def row(expr):
        i,j=expr.children()
        if expr.decl().kind()==z3.Z3_OP_LE:i,j=j,i
        assert expr.decl().kind()in (z3.Z3_OP_LE,z3.Z3_OP_GE)
        A,a0=lin(i-j)
        if all(v==-1 for v in A.values())and A:
            return ((1<<n)-1)^sum(1<<j for j in A),15-a0
        assert all(v==1 for v in A.values()),A
        return sum(1<<j for j in A),-a0
    F=[]
    for f in S0.assertions():
        if z3.is_eq(f):
            assert f.arg(1).as_long()==15;continue
        L=f.children()if z3.is_or(f)else [f]
        if all(z3.is_distinct(z)for z in L):
            M={int(str(z.arg(0))[1:]):z.arg(1).as_long()for z in L}
            assert len(M)==n and sum(M.values())==15
            R=[(1<<j,v+1)for j,v in M.items()]
        else:R=[row(z)for z in L]
        if any(b<=0 for J,b in R):continue
        F.append(tuple(sorted(set((J,b)for J,b in R if J and b<=15))))
    F=sorted(set(F))
    print(E['helpers'],'clauses',len(F),collections.Counter(len(g)for g in F),flush=True)
    return dict(helpers=E['helpers'],n=n,F=F)

out=[]
for E in H:
    if E['helpers']in R:out.append(run(D0[tuple(E['helpers'])],E))
with Path(f'FMM-A1054-transfer-capacity-cover-offset{a.offset}{a.tag}.txt').open('x')as file:
    print(len(out),file=file)
    for z in out:
        print(z['n'],len(z['F']),*z['helpers'],file=file)
        for g in z['F']:print(len(g),*(p for item in g for p in item),file=file)
