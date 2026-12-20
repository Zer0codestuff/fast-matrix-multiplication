"""Constructive rank-23 pilot on near 24-product synchronized quartet packets."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=6)
p.add_argument('--seconds',type=int,default=65);p.add_argument('--steps',type=int,default=620);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
np_rng=np.random.default_rng(59183)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
F=json.load(open('FMM-A892-quad-common-seed0-full313.json'))
s=Path('fmm_a969_residual_rank18_als.py').read_text()
exec(s[s.index('def approx('):s.index('def exact(')])
S=s[s.index('def exact('):s.index('out=[];win=None')].replace('range(18)','range(A[0].shape[1])').replace('FMM-A969-verified-exact-Q312-ALS.json','FMM-A1055-verified-tied-Q312-ALS.json')
exec(S)
B0=json.load(open('FMM-A913-tied-packet-binary-export.json'))
V=list(map(int,Path('FMM-A918-tied-bridge-delta-archive.txt').read_text().split()));P=iter(V)
archive=[]
if next(P)==len(B0):
    for e in B0:
        X=[]
        for _ in range(next(P)):
            g=[tuple(next(P)for j in range(3))for k in range(next(P))]
            if len(g)==24 and all(all(t)for t in g):X.append(g)
        archive.append(X)
def bitlift(A,inv,D):
    B=[]
    for z in A:
        t=[]
        for k,x in enumerate(z):
            r=0
            for j in range(x.bit_length()):
                if x>>j&1:r^=inv[k][j]
            t.append([(r>>j)&1 for j in D[k]])
        B.append(t)
    return [np.array(x,dtype=float).T for x in zip(*B)]
out=[];win=None
for i in range(a.offset,min(len(B0),a.offset+a.limit)):
    if time.monotonic()>deadline:break
    b=B0[i];J=b['physical_slots'];T=compact(J);A=[np.array(M,dtype=float).T for M in zip(*T)];Y=approx(A)
    assert len(T)==24
    D=[list(sp.Matrix([F[k][i]for i in J]).rref()[1])for k in 'uvw']
    seeds=[('physical',A)]
    if i<len(archive) and archive[i]:
        ext=sorted(archive[i],key=lambda Z:-sum(t[1]not in b['colors']for t in Z))[:2]
        for j,z in enumerate(ext):
            W=bitlift(z,b['inverse'],D)
            seeds.append((f'binary{j}',W))
    errors=[]
    for tag,S0 in seeds:
        energy=np.prod(np.array([np.linalg.norm(W,axis=0)for W in S0]),axis=0)
        idx=list(np.argsort(energy)[:2])+[rng.randrange(24)]
        for t in idx:
            if time.monotonic()>deadline:break
            W=[np.delete(x,t,axis=1) for x in S0]
            m=.02 if tag=='physical'else .09
            W=[w+m*np_rng.standard_normal(w.shape)for w in W]
            r,Z=als(Y,W,a.steps);errors.append(dict(seed=tag,drop=int(t),residual=r))
            if r<1e-7:
                win=exact(Z,J)
                if win:break
        if win:break
    print(i,b['slots'],len(errors),min((r['residual']for r in errors),default=None),win,flush=True)
    out.append(dict(packet=i,slots=b['slots'],errors=errors,witness=win))
    if win:break
with Path(f'FMM-A1055-tied-quartet-rank23-ALS-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),'witness',win,flush=True)
