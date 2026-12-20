"""Numerical continuation from a nearby tensor with a known one-product removal."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=6)
p.add_argument('--seconds',type=int,default=80);p.add_argument('--steps',type=int,default=180);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
np_rng=np.random.default_rng(59183)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
s=Path('fmm_a969_residual_rank18_als.py').read_text()
exec(s[s.index('def approx('):s.index('def exact(')])
S=s[s.index('def exact('):s.index('out=[];win=None')].replace('range(18)','range(A[0].shape[1])').replace('FMM-A969-verified-exact-Q312-ALS.json','FMM-A1056-verified-exact-Q312-ALS.json')
exec(S)
def ps(X):return [np.copy(x)for x in X]
def go(A,Y,j):
    E=np.einsum('i,j,k->ijk',*(X[:,j]for X in A))
    B=[np.delete(X,j,axis=1)for X in A]
    lo=0.0;eps=1.0;step=.075;T=[];win=None;err=None
    for _ in range(24):
        if time.monotonic()>deadline or eps<=0:break
        x=max(lo,eps-step)
        F0=Y-x*E;err,B0=als(F0,ps(B),a.steps)
        T.append(dict(from_point=eps,to_point=x,residual=err))
        if B0 is not None and (err<max(.002,(eps-x)*.12)or step<.012):
            B=B0;eps=x;step=min(.15,step*1.25)
        else:step*=.5
        if step<.002:break
    err,C=als(Y,ps(B),2*a.steps)
    return eps,T,err,C
cases=[([17,236,243,244,249],None),([22,113,178,180,187],None),([55,113,162,172,180],None)]
for e in json.load(open('FMM-A993-widthsix-affine-deformations-offset0.json'))['results']:
    if e['seed']:cases.append((e['helpers'],e['seed']))
out=[];win=None
for h,file in cases[:a.limit]:
    if time.monotonic()>deadline:break
    J=I+h;T=compact(J);A=[np.array(M,dtype=float).T for M in zip(*T)];Y=approx(A)
    if file:
        W=json.load(open(file));P=[list(sp.Matrix([F[k][i]for i in J]).rref()[1])for k in 'uvw']
        A=[np.array([[float(Q(W[k][i][j]))for j in P0]for i in range(313-len(J),313)],dtype=float).T for k,P0 in zip('uvw',P)]
        assert np.linalg.norm(approx(A)-Y)<1e-8
    costs=np.prod(np.array([np.linalg.norm(X,axis=0)for X in A]),axis=0)
    J0=list(np.argsort(costs)[:2]);result=[]
    for j in J0:
        if time.monotonic()>deadline:break
        eps,steps,err,B=go(A,Y,int(j));result.append(dict(drop=int(j),reached_epsilon=eps,history=steps,relative_residual=err))
        if err<1e-7:
            win=exact(B,J)
            if win:break
    print(h,len(result),[(x['drop'],x['reached_epsilon'],x['relative_residual'])for x in result],win,flush=True)
    out.append(dict(helpers=h,seed=file,trials=result,witness=win))
    if win:break
with Path(f'FMM-A1056-rank-removal-homotopy-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),'witness',win,flush=True)
