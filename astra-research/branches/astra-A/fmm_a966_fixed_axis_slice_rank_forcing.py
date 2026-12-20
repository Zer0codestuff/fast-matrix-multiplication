"""Contraction certificates forcing use of each fixed-factor line in width-five packets."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--offset',type=int,default=0)
p.add_argument('--limit',type=int,default=50);p.add_argument('--max-support',type=int,default=6);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
def small_rank(M):return flint.nmod_mat((M%101).tolist(),101).rank()
def poly(k,J,T):
    M=sp.Matrix([t[k]for t in T]);A=M.T.nullspace()
    Q0=sp.Matrix.hstack(*A).T if A else sp.zeros(0,len(T))
    Q1=np.array([[int(math.lcm(*(int(sp.denom(x))for x in r))*x)%101 for x in r]
                 for r in Q0.tolist()],dtype=np.int64)
    u,v=[i for i in range(3)if i!=k];P=[np.outer(t[u],t[v])for t in T]
    forced=set();out=[];trials=0
    for m in range(1,a.max_support+1):
        for S in itertools.combinations(range(len(T)),m):
            if time.monotonic()>deadline:return out,trials
            if all(j in forced for j in S):continue
            trials+=1
            X=sp.Matrix([[Q0[i,j]for j in S]for i in range(Q0.rows)])
            if small_rank(Q1[:,list(S)])==len(S):continue
            L=X.nullspace()
            if not L:continue
            W=L+[sum((rng.choice((1,2,-1)) *y for y in L),sp.zeros(m,1))for _ in range(2)]
            for q in W:
                I=[j for j in range(m)if q[j]]
                if all(S[j] in forced for j in I):continue
                h=math.lcm(*(int(sp.denom(q[j]))for j in I));z=[int(h*q[j])for j in I]
                M0=sum((P[S[j]]*t for j,t in zip(I,z)))
                r=small_rank(M0)
                if r!=len(I):continue
                used=[S[j]for j in I]
                forced.update(used)
                out.append(dict(slots=used,weights=z,slice_rank=r))
        if len(forced)==len(T):break
    return out,trials
out=[]
for h in R:
    if time.monotonic()>deadline:break
    J=I+h;T=compact(J);s=[]
    for k in range(3):
        F0,n=poly(k,J,T);R0=sorted(set().union(*(set(d['slots'])for d in F0)))
        s.append(dict(axis=k,certificates=F0,tested=n,forced=R0))
    print(h,[len(x['forced'])for x in s],flush=True)
    out.append(dict(helpers=h,axes=s))
with Path(f'FMM-A966-fixed-axis-slice-rank-forcing-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),'fully forced charts',sum(len(q['forced'])==19 for r in out for q in r['axes']),flush=True)
