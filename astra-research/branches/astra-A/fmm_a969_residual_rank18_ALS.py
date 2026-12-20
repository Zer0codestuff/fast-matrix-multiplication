"""Exploratory rank-18 continuation from exact, helper-moving rank-19 seeds."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--offset',type=int,default=0)
p.add_argument('--limit',type=int,default=12);p.add_argument('--steps',type=int,default=600);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173);np_rng=np.random.default_rng(59183)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
E=json.load(open('FMM-A951-helper-moving-tangent-atlas-offset0.json'));E0={tuple(t['helpers']):t['path']for t in E['results']if t['linear_exact']}
def approx(A):return np.einsum('ip,jp,kp->ijk',*A,optimize=True)
def als(T,A,steps):
    d=np.linalg.norm(T);best=1e40;Z=None
    U=[np.moveaxis(T,j,0).reshape(T.shape[j],-1)for j in range(3)]
    def gauge(A):
        for k in (0,1):
            s=np.linalg.norm(A[k],axis=0);s[s==0]=1;A[k]/=s;A[2]*=s
    gauge(A)
    for n in range(steps):
        if n%25==0 and time.monotonic()>deadline:break
        for k in range(3):
            i,j=[x for x in range(3)if x!=k]
            B,C=A[i],A[j];H=np.einsum('ip,jp->ijp',B,C,optimize=True).reshape(B.shape[0]*C.shape[0],B.shape[1])
            G=(B.T@B)*(C.T@C);l=np.trace(G)/len(G)*1e-11+1e-13
            G.flat[::len(G)+1]+=l
            try:A[k]=np.linalg.solve(G,(U[k]@H).T).T
            except np.linalg.LinAlgError:A[k]=(U[k]@H)@np.linalg.pinv(G)
        gauge(A)
        if n%20==0 or n+1==steps:
            e=float(np.linalg.norm(T-approx(A))/d)
            if e<best:best=e;Z=[w.copy()for w in A]
            if e<1e-9:break
    return best,Z
def exact(A,J):
    P=[]
    for k in 'uvw':
        M=sp.Matrix([F[k][i]for i in J]).T;B=sp.Matrix.hstack(*M.columnspace());J0=list(B.T.rref()[1])
        P.append([[Q(str(x))for x in r]for r in (B*B[J0,:].inv()).tolist()])
    R=[w.copy()for w in A]
    for k in (0,1):
        for j in range(18):
            r=R[k][np.argmax(abs(R[k][:,j])),j]
            if r==0:return None
            R[k][:,j]/=r;R[2][:,j]*=r
    for b in (3,10,40,120,1000):
        C=[[[Q(float(x)).limit_denominator(b)for x in v]for v in w.T]for w in R]
        L=[]
        for j in range(18):
            L.append(tuple(tuple(sum(x*y for x,y in zip(row,C[k][j]))for row in P[k])for k in range(3)))
        orig=[tuple(F[k][i]for k in 'uvw')for i in J]
        if expand(L)!=expand(orig):continue
        X=set(J);W=[tuple(F[k][i]for k in 'uvw')for i in range(313)if i not in X]+L
        assert expand(W)==truth
        file=Path('FMM-A969-verified-exact-Q312-ALS.json')
        with file.open('x')as f:json.dump(dict(n=F['n'],m=len(W),**{s:[[str(x)for x in v]for v in M]for s,M in zip('uvw',zip(*W))}),f,separators=(',',':'));f.write('\n')
        return str(file)
    return None
out=[];win=None
P=R[:]
# Visit a structurally hard packet early rather than spending all budget on one group.
P.sort(key=lambda h:(h!=[55,113,162,172,180],tuple(h)not in E0,tuple(h)))
for h in P[:a.limit]:
    if time.monotonic()>deadline:break
    J=I+h;T=compact(J);A=[np.array(M,dtype=float).T for M in zip(*T)];Y=approx(A)
    SEEDS=[A]
    s=E0.get(tuple(h))
    if s:
        V=json.load(open(s));Q0=[list(sp.Matrix([F[k][i]for i in J]).rref()[1])for k in 'uvw']
        W=[np.array([[float(Q(V[k][i][j]))for j in Q0[m]]for i in range(294,313)],dtype=float).T for m,k in enumerate('uvw')]
        assert np.linalg.norm(Y-approx(W))<1e-8;SEEDS.append(W)
    R0=[]
    for i,W in enumerate(SEEDS):
        C=np.prod(np.array([np.linalg.norm(A0,axis=0)for A0 in W]),axis=0)
        candidates=list(np.argsort(C)[:3]);candidates+=rng.sample([j for j in range(19)if j not in candidates],3)
        for t in candidates:
            if time.monotonic()>deadline:break
            P0=[np.delete(A0,t,axis=1) for A0 in W]
            scale=np_rng.choice([0,.005,.02]);P0=[A0+scale*np_rng.standard_normal(A0.shape) for A0 in P0]
            r,Z=als(Y,P0,a.steps)
            if Z is None:continue
            R0.append(dict(seed=i,drop=int(t),relative_residual=r,max_factor=max(float(abs(x).max())for x in Z)))
            if r<1e-7:
                win=exact(Z,J)
                if win:print('VERIFIED',win,h,flush=True);break
        if win:break
    out.append(dict(helpers=h,trials=R0))
    print(h,len(R0),'relative residual best',min((r['relative_residual']for r in R0),default=None),'witness',win,flush=True)
    if win:break
with Path('FMM-A969-residual-rank18-ALS.json').open('x')as f:
    json.dump(dict(results=out,witness=win),f,indent=2);f.write('\n')
