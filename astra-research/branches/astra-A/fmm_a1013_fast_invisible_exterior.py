"""Remove the visible outside atoms, then constrain the same invisible ones."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=1)
p.add_argument('--seconds',type=int,default=65);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
s=Path('fmm_a974_two_external_cocircuit_occupancy.py').read_text();exec(s[s.index('def rk('):s.index('def run(')])
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C0={tuple(z['helpers']):z for z in json.load(open('FMM-A1002-projection-koszul-cuts-e3-offset0.json'))}
H=json.load(open('FMM-A1010-outside-visibility-and-pencils-offset0.json'))
def st(V,r):
    return sp.Matrix.hstack(*V)if V else sp.zeros(r,0)
def run(E,H):
    ax=E['axis'];u,v=[k for k in range(3)if k!=ax];T=compact(I+E['helpers'])
    L=[tuple(x)for x in E['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
    W=sp.Matrix(L);assert W.rank()==W.cols
    Z=[sp.zeros(len(T[0][u]),len(T[0][v]))for j in L]
    for t in T:
        v0=list(t[ax]);f=math.gcd(*v0)*(1 if next(x for x in v0 if x)>0 else -1)
        Z[S[tuple(x//f for x in v0)]]+=f*sp.Matrix(t[u])*sp.Matrix(t[v]).T
    X=[sum((c*Z[j] for j,c in zip(p['J'],p['y'])),sp.zeros(*Z[0].shape))for p in E['cuts']]
    m=H['profile'];r=min(H['modals']);b=18-sum(m)-r
    U,V=[sp.Matrix(A).applyfunc(sp.Rational)for A in H['physical_uw_spaces']]
    A,B=[st(K.T.nullspace(),K.rows).T for K in (U,V)]
    # For A.T removing physical U-visible directions and for B.T the
    # other projection, not subtracting hypothetical original products.
    proof=None;counts=collections.Counter()
    spaces=[sp.eye(U.rows),sp.eye(V.rows)];links=[[],[]]
    axes=H['independent_outside_axes'];sides=[0,1,2]if len(axes)==2 else [1-int(k)for k in axes]
    def intmat(M):
        D=math.lcm(*(int(sp.denom(x))for x in M));return M*D
    A=intmat(A);B=intmat(B)
    F={side:[A*w if side==0 else w*B.T if side==1 else A*w*B.T for w in X]for side in sides}
    FF={side:[[[int(v)%103 for v in x]for x in M.tolist()]for M in U0]for side,U0 in F.items()}
    J0=[dict(J=[i],sup=p['J'])for i,p in enumerate(E['cuts'])]
    J0+=sorted(C0[tuple(E['helpers'])]['cuts'],key=lambda t:(len(t['J']),len(t['sup'])))
    tested=set()
    for z in J0:
        if time.monotonic()>deadline:break
        cap=sum(m[i]for i in z['sup'])+b;J=z['J'];p=tuple(J)
        if p in tested:continue
        tested.add(p)
        for side in sides:
            for k in ([(1-side)]if side in (0,1) else [0,1]):
                import numpy as np
                N0=np.concatenate([np.array(FF[side][j][::]) if not k else np.array(FF[side][j]).T for j in J],axis=1)
                r0=flint.nmod_mat(N0.tolist(),103).rank()
                if r0>cap:
                    proof=dict(reason='projected-rank',removal=side,panel=J,flattening=k,rank=r0,cap=cap);break
                if r0!=cap:continue
                counts['tight'+str(side)+str(k)]+=1
                if (side,k)not in [(0,1),(1,0)]:continue
                U0=sp.Matrix.hstack(*[F[side][j]if not k else F[side][j].T for j in J])
                s=(V,U)[side];old=spaces[k];N0=st(U0.columnspace(),U0.rows)
                new=meet(old,N0);links[k].append(dict(removal=side,panel=J,flattening=k))
                spaces[k]=new
                if rk(new.row_join(s))-s.cols<b:
                    proof=dict(reason='rank-outside-visible-space',side=k,records=links[k],remaining=b,
                               measured=rk(new.row_join(s))-s.cols);break
            if proof:break
        if proof:break
    print(H['helpers'],m,r,b,dict(counts),proof,flush=True)
    return dict(helpers=H['helpers'],profile=m,visible=r,remaining=b,counts=dict(counts),proof=proof)
out=[]
for E in H:
    if time.monotonic()>deadline:break
    z=tuple(E['helpers'])
    if E['helpers'] not in R or not E['independent_outside_axes']or 'physical_uw_spaces'not in E:continue
    out.append(run(D0[z],E))
with Path(f'FMM-A1013-fast-invisible-exterior-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),sum(x['proof']is not None for x in out),flush=True)
