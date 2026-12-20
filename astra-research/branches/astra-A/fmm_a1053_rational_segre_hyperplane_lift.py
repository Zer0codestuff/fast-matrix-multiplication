"""Enumerate retained dyad hyperplanes in the expanded rational pair bank."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--limit',type=int,default=6)
p.add_argument('--offset',type=int,default=0);p.add_argument('--normal-limit',type=int,default=1000000);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a962_joint_same_axis_group_contacts.py').read_text();exec(s[s.index("s=Path('fmm_a951"):s.index('E=json.load')])
raw=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text()
exec(raw[raw.index('def expand('):raw.index('def compact(')].replace('def expand(', 'def expand_phys('))
s=Path('fmm_a993_widthsix_joined_affine_deformations.py').read_text()
exec(s[s.index('def lift20('):s.index('def iprim(')].replace('FMM-A993-Q-full','FMM-A1053-Q-full'))
def ints(v):
    D=math.lcm(*(int(sp.denom(x))for x in v));z=[int(x*D)for x in v];g=math.gcd(*z)
    return tuple(x//(g if next(x for x in z if x)>0 else -g)for x in z)
def r0(A):
    return flint.fmpq_mat([[str(z)for z in row]for row in A.tolist()]).rref()[1]
def mat(A):
    return sp.Matrix.hstack(*A.columnspace())if any(A)else sp.zeros(A.rows,0)
def graft(T,ax,extra):
    u,v=[k for k in range(3)if k!=ax];Y=sp.zeros(len(T[0][u])*len(T[0][v]),len(T[0][ax]))
    B=[]
    for z in T:
        X=vec(z[u])*vec(z[v]).T;Y+=sp.Rational(z[3])*X.reshape(Y.rows,1)*vec(z[ax]).T
        B.append((ints(z[u]),ints(z[v])))
    P=list(dict.fromkeys(B+extra));C=[(vec(u)*vec(v).T).reshape(Y.rows,1)for u,v in P]
    D=sp.Matrix.hstack(*C);Q0=mat(D);B0=Q0.gauss_jordan_solve(D)[0];Y0=Q0.gauss_jordan_solve(Y)[0]
    M0=mat(Y0);N=sp.Matrix.hstack(*M0.T.nullspace());q=N.cols
    W=B0.T*N;V={ints(row)for row in W.tolist()if any(row)};V=sorted(V)
    hit=set();proofs=0;complete=True;ranktests=0;probes=0
    rows=[ints(row)if any(row)else (0,)*q for row in W.tolist()]
    for J in itertools.combinations(V,q-1):
        probes+=1
        if probes>a.normal_limit or time.monotonic()>deadline:complete=False;break
        M=flint.fmpz_mat(J) if J else flint.fmpz_mat(0,q)
        A,r=M.nullspace()
        if r!=1:continue
        f=ints([int(A[i,0])for i in range(q)])
        if f in hit:continue
        hit.add(f);I0=[i for i,w in enumerate(rows)if not sum(x*y for x,y in zip(w,f))]
        if len(I0)<M0.cols:continue
        Q1=B0[:,I0];r=r0(Q1)
        if r<M0.cols:continue
        ranktests+=1
        if r0(Q1.row_join(M0))!=r:continue
        G=list(Q1.rref()[1]);C=Q1[:,G];U0=C.gauss_jordan_solve(Y0)[0]
        S=[]
        for i,j in enumerate(G):
            if not any(U0[i,:]):continue
            t=[None]*3;t[u],t[v]=P[I0[j]];t[ax]=bt(U0[i,:]);S.append(prim(t))
        if len(S)<len(T):return S,dict(normals=len(hit),probes=probes,ranktests=ranktests,complete=False,projected_atoms=len(V))
    return None,dict(normals=len(hit),probes=probes,ranktests=ranktests,complete=complete,projected_atoms=len(V))
E=[z for f in glob.glob('FMM-A993-widthsix-affine-deformations-offset*.json')for z in json.load(open(f))['results']if z['seed']]
K=json.load(open('FMM-A1051-sparse-segre-sections-offset0.json'))
K={tuple(z['helpers']):z for z in K if z['new_dyads']}
out=[];win=None
for e in E[:a.limit]:
    if time.monotonic()>deadline:break
    z=K.get(tuple(e['helpers']))
    if z is None:continue
    W=json.load(open(e['seed']));S=I+e['helpers'];J0=[list(sp.Matrix([F[k][i]for i in S]).rref()[1])for k in 'uvw']
    Z=[tuple(tuple(Q(W[k][i][j])for j in J)for k,J in zip('uvw',J0))for i in range(293,313)]
    assert expand_phys(Z)==expand_phys(compact(S));T=tuple(prim(t)for t in Z)
    V,stats=graft(T,z['axis'],[(tuple(u),tuple(v))for u,v in z['new_dyads']])
    if V is not None:
        assert expand(V)==expand(T);win=lift20(V,S,f'hyperplane-segre-{len(out)}')
    print(e['helpers'],z['axis'],stats,win,flush=True)
    out.append(dict(helpers=e['helpers'],axis=z['axis'],stats=stats,witness=win))
    if win:break
with Path(f'FMM-A1053-rational-segre-hyperplane-lift-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),'witness',win,flush=True)
