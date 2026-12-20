"""Recompute cocircuits in the native-only quotient, with actual native multiplicities."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=2)
p.add_argument('--seconds',type=int,default=65);p.add_argument('--tag',required=True);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C=json.load(open('FMM-A1042-last-two-invisible-subcharts.json'))
def st(V,r):
    return sp.Matrix.hstack(*V)if V else sp.zeros(r,0)
def record(M):
    return [[str(x)for x in r]for r in M.tolist()]
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def prim(v):
    D=math.lcm(*(int(sp.denom(x))for x in v));z=[int(x*D)for x in v];g=math.gcd(*z)
    return tuple(x//(g if next(x for x in z if x)>0 else -g)for x in z)
def run(e):
    m=e['profile'];h=e['helpers'];E=D0[tuple(h)];T=compact(I+h)
    L=[tuple(x)for x in E['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
    W=sp.Matrix(L);dims=[len(k)for k in T[0]]
    J=[i for i in range(n)if m[i]];K=W[J,:];B=K.T.nullspace();d=len(B)
    comp=[st(sp.Matrix.hstack(*[read(z[k])for z in e['external_bases']]).T.nullspace(),dims[k]).T for k in (0,2)]
    comp=[sp.Matrix([prim(row)for row in P.tolist()]) for P in comp]
    X=[sp.Matrix(A).T for A in zip(*T)]
    V0=st(K.nullspace(),K.cols)
    piv=list(K.T.rref()[1]);Lv=K[piv,:]
    rows=list(Lv.rref()[1]);A=Lv[:,rows].inv()
    def func(f):
        g=[0]*K.cols;v=A*f[piv,:]
        for j,r in enumerate(rows):g[r]=v[j]
        assert K*sp.Matrix(g)==f
        return sp.Matrix(g)
    q0=[prim(q)for q in B]
    variants=[(k,P,sp.eye(dims[2-k])) for k,P in zip((0,2),comp)]
    # Physical U/W quotients are easy to reread based on independent raw slots.
    data=[(P if k==0 else Q, Q if k==0 else P)for k,P,Q in variants]
    proof=None;counts=collections.Counter();tight=[]
    for axis,(P,Q)in enumerate(data):
        du,dv=P.rows,Q.rows
        U=np.array((P*X[0]).tolist(),dtype=np.int64)%101
        V=np.array((Q*X[2]).tolist(),dtype=np.int64)%101
        raw=np.array(X[1].tolist(),dtype=np.int64)%101
        for j in range(1,d+2):
            for U0 in itertools.combinations(range(len(J)),j):
                counts['tested']+=1
                if counts['tested']%127==0 and time.monotonic()>deadline:break
                B=flint.fmpz_mat([[q[i]for i in U0]for q in q0]) if q0 else flint.fmpz_mat(0,j)
                N,r=B.nullspace()
                if r!=1 or any(not N[i,0]for i in range(j)):continue
                q=sp.zeros(len(J),1)
                for i,k in enumerate(U0):q[k]=int(N[i,0])
                f=prim(func(q));counts['cocircuits']+=1
                cap=sum(m[J[k]]for k in U0)
                c=(np.array([j%101 for j in f],dtype=np.int64)@raw)%101
                # Add arbitrary original native-annihilator shifts; every
                # such shift has become zero in these projected tensors.
                M=np.einsum('t,it,jt->ij',c,U,V,optimize=True)%101
                rank=flint.nmod_mat(M.tolist(),101).rank()
                if rank>=cap:
                    rec=dict(side=axis,physical_projectors=[record(P),record(Q)],contraction=f,
                             cap=cap,rank_lower=rank,active=[J[k]for k in U0])
                    if rank>cap:proof=rec;break
                    tight.append(rec);counts['tight']+=1
            if proof or time.monotonic()>deadline:break
        if proof or time.monotonic()>deadline:break
    print(h,m,e['subchart'],dict(counts),proof,flush=True)
    return dict(helpers=h,profile=m,subchart=e['subchart'],proof=proof,tight=tight,counts=dict(counts))
out=[]
for e in C[:a.limit]:
    if time.monotonic()>deadline:break
    out.append(run(e))
with Path(f'FMM-A1043-native-quotient-cocircuits-{a.tag}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(out),sum(x.get('proof')is not None for x in out),flush=True)
