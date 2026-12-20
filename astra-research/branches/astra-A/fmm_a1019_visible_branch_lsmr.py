"""Numerical constructions with exact quotient-visible rank-one directions."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import least_squares
from scipy.sparse.linalg import LinearOperator
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=10)
p.add_argument('--seconds',type=int,default=65);p.add_argument('--steps',type=int,default=170)
p.add_argument('--input',required=True);p.add_argument('--tag',required=True)
a=p.parse_args();deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
np_rng=np.random.default_rng(59183)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
s=Path('fmm_a969_residual_rank18_als.py').read_text()
exec(s[s.index('def approx('):s.index('def als(')])
exec(s[s.index('def exact('):s.index('out=[];win=None')].replace('FMM-A969-verified-exact-Q312-ALS.json','FMM-A1019-verified-exact-Q312-ALS.json'))
s=Path('fmm_a984_fixed_native_external_als.py').read_text()
exec(s[s.index("def orth("):s.rindex("out=[];win=None")])

def polish(Y,A,B,seconds):
    dy=Y.shape;h=A[0].shape[1];t0=time.monotonic();limit=min(deadline,t0+seconds)
    coef=[[B[k][i].T@A[k][:,i]for i in range(h)]for k in range(3)]
    for k in (0,1):
        for j in range(h):
            v=coef[k][j];i=np.argmax(abs(v))
            if abs(v[i])>1e-10:coef[2][j]*=v[i];v/=v[i]
    fix=[[np.argmax(abs(coef[k][j]))if k<2 and np.max(abs(coef[k][j]))>.01 else -1
          for j in range(h)]for k in range(3)]
    coords=[(k,j,i)for k in range(3)for j in range(h)for i in range(B[k][j].shape[1])if i!=fix[k][j]]
    def setcoef(x,copy=True):
        C=[[z.copy()if copy else np.zeros(len(z))for z in R]for R in coef]
        for (k,j,i),t in zip(coords,np.ravel(x)):C[k][j][i]=t
        return [np.column_stack([P@q for P,q in zip(V,R)])for V,R in zip(B,C)]
    def f(x):
        if time.monotonic()>limit:raise TimeoutError
        return (approx(setcoef(x))-Y).reshape(-1)
    def jac(x):
        if time.monotonic()>limit:raise TimeoutError
        A=setcoef(x)
        def mv(y):
            Z=setcoef(y,False)
            return sum(np.einsum('ip,jp,kp->ijk',*[Z[j]if j==k else A[j]for j in range(3)],optimize=True)for k in range(3)).reshape(-1)
        def rv(y):
            V=np.reshape(y,dy);R=[]
            for k,sub in enumerate(('ip','jp','kp')):
                idx=[j for j in range(3)if j!=k]
                w=np.einsum('ijk,'+','.join(['ip','jp','kp'][j]for j in idx)+'->'+sub,V,*(A[j]for j in idx),optimize=True)
                R.append([B[k][i].T@w[:,i]for i in range(h)])
            return np.array([R[k][j][i]for k,j,i in coords])
        return LinearOperator((Y.size,len(coords)),matvec=mv,rmatvec=rv,dtype=float)
    x0=np.array([coef[k][j][i]for k,j,i in coords]);best=[np.linalg.norm(approx(A)-Y),A]
    def objective(x):
        v=f(x);q=np.linalg.norm(v)
        if q<best[0]:best[:]=q,setcoef(x)
        return v
    try:least_squares(objective,x0,jac=jac,method='trf',tr_solver='lsmr',max_nfev=150,
                      gtol=1e-11,ftol=1e-11,xtol=1e-11,tr_options=dict(maxiter=70))
    except TimeoutError:pass
    return best[0]/np.linalg.norm(Y),best[1]
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C=json.load(open(a.input));out=[];win=None
for e in [z for z in C if z['exclusion']is None][:a.limit]:
    if time.monotonic()>deadline:break
    h=e['helpers'];m=e['profile'];J=I+h;T=compact(J);Y0=[np.array(M,dtype=float).T for M in zip(*T)];Y=approx(Y0)
    E=D0[tuple(h)];L=[tuple(x)for x in E['lines']];bank={z:i for i,z in enumerate(L)}
    dims=[len(t)for t in T[0]];n=len(L)
    V=[j for j in range(n)for _ in range(m[j])]+[n]*len(e['external_bases'])
    assert len(V)==18
    map0={}
    for i,t in enumerate(T):
        v=list(t[1]);g=math.gcd(*v)*(1 if next(x for x in v if x)>0 else -1)
        map0.setdefault(bank[tuple(x//g for x in v)],[]).append(i)
    B=[[]for _ in dims]
    for j in V[:sum(m)]:
        N0=[np.array([[float(Q(x))for x in row]for row in W])for W in e['native_bases'][str(j)]]
        for ax,A0 in enumerate([N0[0],np.array([L[j]]).T,N0[1]]):B[ax].append(orth(A0))
    for j in e['external_bases']:
        for ax, A0 in enumerate(j):
            B[ax].append(orth(np.array([[float(Q(x))for x in row]for row in A0])))
    if any(not B0.shape[1]for L0 in B for B0 in L0):continue
    MISSING=[t for j,L0 in map0.items()for t in L0[m[j]:]]
    rows=[];best=(1e40,None)
    for k in range(3):
        if time.monotonic()>deadline:break
        U=[[] for _ in range(3)];seen=collections.Counter()
        for i,j in enumerate(V):
            if j<n and seen[j]<len(map0[j]):
                t=map0[j][seen[j]];seen[j]+=1
                for ax in range(3):
                    x=Y0[ax][:,t]+(0.01 if k==0 else .03*k)*np_rng.standard_normal(dims[ax])
                    P=B[ax][i];U[ax].append(P@(P.T@x))
            else:
                for ax in range(3):
                    P=B[ax][i];z=P@np_rng.standard_normal(P.shape[1])*0.25
                    if j==n and MISSING:
                        x0=Y0[ax][:,MISSING[(i+k)%len(MISSING)]]
                        z+=P@(P.T@x0)
                    U[ax].append(z)
        A=[np.array(w).T for w in U]
        err,Z=fit(Y,A,B);rows.append(err)
        if err<best[0]:best=(err,Z)
        if err<1e-7:
            win=exact(Z,J)
            if win:break
    if not win and best[1]is not None and time.monotonic()<deadline:
        q,Z=polish(Y,best[1],B,20);rows.append(q)
        if q<1e-7:win=exact(Z,J)
    print(h,e['visible_distribution'],'best',min(rows,default=None),'witness',win,flush=True)
    out.append(dict(helpers=h,multiplicity=m,visible_distribution=e['visible_distribution'],errors=rows,witness=win))
    if win:break
with Path(f'FMM-A1019-visible-branch-lsmr-{a.tag}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),'witness',win,flush=True)
