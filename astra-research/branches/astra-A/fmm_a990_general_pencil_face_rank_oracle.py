"""Contractions killing the shared exceptional directions reconstructed by A979."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=8)
p.add_argument('--seconds',type=int,default=70);p.add_argument('--probes',type=int,default=20000)
p.add_argument('--seed-file',default='FMM-A979-saturated-pencil-externals-offset0.json');p.add_argument('--tag',default='');a=p.parse_args();deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
def intvec(v):
    D=math.lcm(*(int(sp.denom(x))for x in v));return tuple(int(x*D)for x in v)
def rk101(M):
    return flint.nmod_mat((M%101).tolist(),101).rank()
def canonical(v):
    g=math.gcd(*v)*(1 if next(x for x in v if x)>0 else -1);return tuple(x//g for x in v)
B=json.load(open(a.seed_file))
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
def run(e):
    m=e['profile'];E=D0[tuple(e['helpers'])];ax=E['axis'];u,v=[k for k in range(3)if k!=ax];T=compact(I+E['helpers'])
    L=[tuple(x)for x in E['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
    W=sp.Matrix(L);assert W.rank()==W.cols
    Z=np.zeros((n,len(T[0][u]),len(T[0][v])),dtype=np.int64)
    for t in T:
        v0=list(t[ax]);f=math.gcd(*v0)*(1 if next(x for x in v0 if x)>0 else -1)
        Z[S[tuple(x//f for x in v0)]]+=f*np.outer(t[u],t[v])
    L0=np.array(L,dtype=np.int64);out=[]
    for state in e['external_direction_spaces']['leaves']:
        if time.monotonic()>deadline:break
        X=[tuple(tuple(w)for w in Y)for Y in state['spaces']];b=len(X);dims=state['dims']
        C=None;probes=0
        face=[(tuple(itertools.chain(*[X[j]for j in J])),b-k)
              for k in range(b,0,-1)for J in itertools.combinations(range(b),k)]
        for Vs,extra in face:
            if time.monotonic()>deadline:break
            P=sp.Matrix(Vs).nullspace()
            if not P:continue
            R0=sp.Matrix.hstack(*P);d=R0.cols
            R0=sp.Matrix.hstack(*[sp.Matrix(intvec(R0[:,j]))for j in range(d)])
            V=W*R0;N0=flint.fmpz_mat([[int(x)for x in row]for row in V.tolist()])
            J0=[i for i in range(n)if m[i]and any(V[i,:])]
            Ab=np.einsum('pj,jab->pab',np.array(V.T.tolist(),dtype=np.int64)%101,Z,optimize=True)%101
            r=max(rk101(np.moveaxis(Ab,k,0).reshape(Ab.shape[k],-1))for k in range(3))
            if r>sum(m[i]for i in J0)+extra:
                C=dict(kind='face-flattening',annihilates=[list(z)for z in Vs],extra=extra,
                       rank_lower=r,capacity=sum(m[i]for i in J0)+extra,face_basis=R0.T.tolist());break
            Q0=set()
            def cut(f):
                nonlocal probes
                if not any(f):return None
                f=canonical(f)
                if f in Q0:return None
                Q0.add(f);probes+=1
                w=[sum(int(x)*y for x,y in zip(row,f))for row in L]
                cap=sum(mi for mi,wi in zip(m,w)if wi)+extra
                if cap>=min(Z.shape[1:]):return None
                g=np.einsum('i,ijk->jk',np.array([wi%101 for wi in w]),Z,optimize=True)%101
                r=rk101(g)
                return dict(kind='face-contraction',annihilates=[list(z)for z in Vs],extra=extra,
                            rank_lower=r,capacity=cap,contraction=f) if r>cap else None
            for f in [R0[:,i]for i in range(d)]+[R0[:,i]+R0[:,j]for i,j in itertools.combinations(range(d),2)]:
                C=cut(intvec(f))
                if C:break
            if C:break
            if d==1:continue
            for h,J in enumerate(itertools.combinations(J0,d-1)):
                if h>=a.probes or h%31==0 and time.monotonic()>deadline:break
                W0=flint.fmpz_mat([[int(V[i,j])for j in range(d)]for i in J])
                K,f=W0.nullspace()
                if f!=1:continue
                P0=[int(K[j,0])for j in range(d)];C=cut(intvec(R0*sp.Matrix(P0)))
                if C:break
            if C:break
        if C and 'face_basis'in C:C['face_basis']=[[int(x)for x in row]for row in C['face_basis']]
        out.append(dict(dims=dims,probes=probes,certificate=C))
        print(e['helpers'],dims,probes,C,flush=True)
    return dict(helpers=e['helpers'],profile=m,faces=out,excluded=bool(out) and len(out)==len(e['external_direction_spaces']['leaves'])
                and e['external_direction_spaces']['complete']and all(y['certificate']is not None for y in out))
out=[]
for E in B:
    if time.monotonic()>deadline:break
    if E['helpers']not in R or E['exclusion']or not E['external_direction_spaces']:continue
    out.append(run(E))
with Path(f'FMM-A990-general-pencil-face-oracle-offset{a.offset}{a.tag}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),sum(x['excluded']for x in out),flush=True)
