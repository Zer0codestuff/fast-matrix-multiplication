"""Geometry-driven exact capacity clauses from families of projected flattenings."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=1)
p.add_argument('--seconds',type=int,default=75);p.add_argument('--models',type=int,default=1000);a=p.parse_args()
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
    idx=[];unknown=[];proofs=[];status='deadline';old=list(H['unknown'])
    for k in range(a.models):
        if time.monotonic()>deadline:break
        if old:m=old.pop(0)
        else:
            S0.set(timeout=max(30,min(3000,int((deadline-time.monotonic())*1000))))
            st=S0.check();status=str(st)
            if st!=z3.sat:break
            m=[S0.model().eval(y).as_long()for y in Y]
        def obs():
            N={(i,k):[]for i in range(n+1)for k in range(2)}
            T={(i,k):[]for i in range(n+1)for k in range(2)};d={}
            for z in A:
                if sum(m[i]for i in z['sup'])+3!=z['rank']or not len(z['N']):continue
                k=z['side']
                for i in [n,*[j for j in z['sup']if m[j]]]:
                    P0=N[i,k];P0.append(z['N']);T[i,k].append(z['idx'])
                    r=rk(np.concatenate(P0,axis=0));dim=dims[k]-r
                    if dim<(m[i]if i<n else 3):
                        return dict(profile=m,group=i,side=k,tight=T[i,k],dimension_upper=dim)
            return None
        e=obs()
        if e is None:
            unknown.append(m);S0.add(z3.Or(*[y!=t for y,t in zip(Y,m)]))
            if len(unknown)>=15:break
        else:
            i=e['group'];T0=e['tight']
            J=[Q[j]>=C[j]['rank']-2 for j in T0]
            if i<n:J.append(Y[i]<=e['dimension_upper'])
            S0.add(z3.Or(*J));proofs.append(e)
    print(E['helpers'],status,'ranks',len(A),'proofs',len(proofs),'unknown',len(unknown),flush=True)
    return dict(helpers=E['helpers'],status=status,flattenings=len(A),proofs=proofs,unknown=unknown)
out=[]
for E in H:
    if E['helpers']in R:out.append(run(D0[tuple(E['helpers'])],E))
with Path(f'FMM-A1047-joint-projected-saturation-cover-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(out),sum(x['status']=='unsat'and not x['unknown']for x in out),flush=True)
