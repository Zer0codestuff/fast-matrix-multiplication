"""Numerical pilot guided by exact native multiset and two external charts."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=10)
p.add_argument('--seconds',type=int,default=65);p.add_argument('--steps',type=int,default=200)
p.add_argument('--input',required=True);p.add_argument('--tag',required=True)
a=p.parse_args();deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
np_rng=np.random.default_rng(59183)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
s=Path('fmm_a969_residual_rank18_als.py').read_text()
exec(s[s.index('def approx('):s.index('def als(')])
exec(s[s.index('def exact('):s.index('out=[];win=None')].replace('FMM-A969-verified-exact-Q312-ALS.json','FMM-A984-verified-exact-Q312-ALS.json'))
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
proof=json.load(open('FMM-A980-pencil-face-oracle-offset0.json'))
PROVEN={(tuple(x['helpers']),tuple(x['profile']))for x in proof if x['excluded']}
cases=[]
for E in json.load(open(a.input)):
    for m in ([E['profile']]if 'profile'in E else E['unknown']):
        if E['helpers'] not in R or E.get('exclusion') or (tuple(E['helpers']),tuple(m))in PROVEN:continue
        L=E.get('external_direction_spaces') or {}
        if L.get('complete')and L['leaves']:
            for _,_,X,Y in L['leaves'][:2]:cases.append((E['helpers'],m,[np.array(X).T,np.array(Y).T]))
        else:cases.append((E['helpers'],m,None))
    if len(cases)>=a.limit:break
def orth(M):
    U,S,V=np.linalg.svd(np.array(M,dtype=float),full_matrices=False)
    return U[:,S>1e-8]
def fit(Y,A,B):
    h=A[0].shape[1]
    Ms=[np.moveaxis(Y,k,0).reshape(Y.shape[k],-1)for k in range(3)]
    ST=[]
    for L in B:
        J=np.cumsum([0]+[P.shape[1]for P in L])
        M=np.zeros((J[-1],J[-1]))
        mask=np.zeros(M.shape,dtype=np.int64)
        for i,j in itertools.product(range(h),repeat=2):
            M[J[i]:J[i+1],J[j]:J[j+1]]=L[i].T@L[j]
            mask[J[i]:J[i+1],J[j]:J[j+1]]=i*h+j
        ST.append((J,M,mask))
    den=np.linalg.norm(Y);best=1e40;Z=None
    for q in range(a.steps):
        if q%10==0 and time.monotonic()>deadline:break
        for k in range(3):
            i,j=[x for x in range(3)if x!=k];P,Q0=A[i],A[j]
            H=np.einsum('ip,jp->ijp',P,Q0,optimize=True).reshape(P.shape[0]*Q0.shape[0],h)
            G=(P.T@P)*(Q0.T@Q0);X=Ms[k]@H
            J,M,mask=ST[k];G0=M*G.flat[mask]
            y=np.concatenate([B[k][i].T@X[:,i]for i in range(h)])
            G0.flat[::len(G0)+1]+=max(1e-14,float(np.trace(G0)/len(G0))*1e-10)
            try:x=np.linalg.solve(G0,y)
            except np.linalg.LinAlgError:x=np.linalg.lstsq(G0,y,rcond=1e-10)[0]
            A[k]=np.column_stack([B[k][i]@x[J[i]:J[i+1]]for i in range(h)])
        for k in (0,1):
            t=np.linalg.norm(A[k],axis=0);t[t==0]=1;A[2]*=t;A[k]/=t
        if q%5==0 or q==a.steps-1:
            e=float(np.linalg.norm(Y-approx(A))/den)
            if e<best:best=e;Z=[w.copy()for w in A]
            if e<1e-8:break
    return best,Z
out=[];win=None
for h,m,extras in cases[:a.limit]:
    if time.monotonic()>deadline:break
    J=I+h;T=compact(J);Y0=[np.array(M,dtype=float).T for M in zip(*T)];Y=approx(Y0)
    E=D0[tuple(h)];L=[tuple(x)for x in E['lines']];bank={z:i for i,z in enumerate(L)}
    dims=[len(t)for t in T[0]];n=len(L)
    e0=18-sum(m);V=[j for j in range(n)for _ in range(m[j])]+[n]*e0
    assert len(V)==18
    map0={}
    for i,t in enumerate(T):
        v=list(t[1]);g=math.gcd(*v)*(1 if next(x for x in v if x)>0 else -1)
        map0.setdefault(bank[tuple(x//g for x in v)],[]).append(i)
    B=[[np.eye(d)for _ in V]for d in dims]
    for i,j in enumerate(V):
        if j<n:B[1][i]=orth(np.array([L[j]]).T)
        elif extras is not None:B[1][i]=orth(extras[i-sum(m)])
    # When a residual contraction reaches all its available products,
    # its two matrix spaces contain all contributing free directions.
    def shared(A,B):
        X=np.linalg.svd(np.column_stack([A,-B]),full_matrices=True)
        rr=np.count_nonzero(X[1]>1e-8)
        return orth(A@X[2][rr:,:A.shape[1]].T)
    for c in E['cuts']:
        if sum(m[j]for j in c['J'])+e0!=c['rank']:continue
        L0=np.array(L,dtype=float);f=np.zeros(n)
        for j,t in zip(c['J'],c['y']):f[j]=t
        ell=np.linalg.lstsq(L0,f,rcond=None)[0];C=np.einsum('ijk,j->ik',Y,ell)
        R0=[orth(C),orth(C.T)]
        for ix,j in enumerate(V):
            if j<n and j not in c['J']:continue
            for ax,U0 in zip((0,2),R0):B[ax][ix]=shared(B[ax][ix],U0)
    if any(not x.shape[1]for w in B for x in w):continue
    MISSING=[t for j,L0 in map0.items()for t in L0[m[j]:]]
    rows=[]
    for k in range(4):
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
        e,Z=fit(Y,A,B)
        rows.append(e)
        if e<1e-7:
            win=exact(Z,J)
            if win:break
    print(h,m,'external dims',[P.shape[1]for P in B[1][-e0:]],'best',min(rows,default=None),'witness',win,flush=True)
    out.append(dict(helpers=h,multiplicity=m,external_dims=[P.shape[1]for P in B[1][-e0:]],errors=rows,witness=win))
    if win:break
with Path(f'FMM-A984-native-external-ALS-{a.tag}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),'witness',win,flush=True)
