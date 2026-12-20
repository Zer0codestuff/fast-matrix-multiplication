"""One common pair of invisible directions across two physical quotients."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=1)
p.add_argument('--seconds',type=int,default=75);p.add_argument('--profiles',type=int,default=12);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
s=Path('fmm_a974_two_external_cocircuit_occupancy.py').read_text();exec(s[s.index('def rk('):s.index('def run(')])
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C=json.load(open('FMM-A1061-visible-exterior-branches-offset1.json'))
H={(tuple(z['helpers']),tuple(z['profile'])):z for z in json.load(open('FMM-A1039-capacity-atlas-quotients-offset1.json'))}
def st(V,r):
    return sp.Matrix.hstack(*V)if V else sp.zeros(r,0)
def record(M):
    return [[str(x)for x in r]for r in M.tolist()]
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def prim(v):
    D=math.lcm(*(int(sp.denom(x))for x in v));z=[int(x*D)for x in v];g=math.gcd(*z)
    return tuple(x//(g if next(x for x in z if x)>0 else -g)for x in z)
def rankmod(M):
    r=[[int(sp.numer(x))*pow(int(sp.denom(x)),-1,101)%101 for x in row]for row in M.tolist()]
    return np.array(r,dtype=np.int64)
def rk101(M):return flint.nmod_mat((M%101).tolist(),101).rank()
def evaldet(M,N,t):
    X=M+t*N;D=math.lcm(*(int(sp.denom(x))for x in X))
    X=X*D
    v=flint.fmpz_mat([[int(z)for z in row]for row in X.tolist()]).det()
    return sp.Rational(int(v),D**X.rows)
def poly_det(M,N,x):
    P=sp.Poly(0,x);c=sp.Poly(1,x);w=[evaldet(M,N,j)for j in range(M.rows+1)]
    for j in range(len(w)):
        P+=w[0]*c;w=[w[i+1]-w[i]for i in range(len(w)-1)];c*=sp.Poly((x-j)/(j+1),x)
    return P
def run(e):
    m=e['profile'];h=e['helpers'];E=D0[tuple(h)];T=compact(I+h)
    L=[tuple(x)for x in E['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
    W=sp.Matrix(L);dims=[len(k)for k in T[0]]
    ax=E['axis'];u,v=[k for k in range(3)if k!=ax]
    Z=[sp.zeros(dims[u],dims[v])for j in L]
    for t in T:
        v0=list(t[ax]);f=math.gcd(*v0)*(1 if next(x for x in v0 if x)>0 else -1)
        Z[S[tuple(x//f for x in v0)]]+=f*sp.Matrix(t[u])*sp.Matrix(t[v]).T
    G=H[tuple(h),tuple(m)];U0,V0=[read(A)for A in G['physical_uw_spaces']]
    deficit=3-sum(e['visible_distribution'])
    if deficit==1:U0=sp.eye(dims[0])
    M0s=[read(z[1]) for z,mode in zip(e['external_bases'],e['external_modes']) if mode=='invisible']
    A=st(U0.T.nullspace(),U0.rows).T;B=st(V0.T.nullspace(),V0.rows).T
    K=sp.Matrix([L[i]for i in range(n)if m[i]]).T
    K=st(K.columnspace(),dims[1])
    C=[];X0=[];Y0=[];F0=[]
    for z in E['cuts']:
        d=dict(zip(z['J'],z['y']));b=sp.Matrix([d.get(i,0)for i in range(n)])
        f=W.gauss_jordan_solve(b)[0];X0.append(sum((c*Z[i]for i,c in enumerate(b)if c),sp.zeros(dims[u],dims[v])))
        Y0.append(b);F0.append(f)
    t0=sp.symbols('t');proof=None;cert=[]
    for side in ([1] if deficit<2 else [0,1,2]):
        X=[A*T if side==0 else T*B.T if side==1 else A*T*B.T for T in X0]
        M0=list(map(rankmod,X))
        for i,j in itertools.combinations(range(len(X)),2):
            if len(cert)>=160:break
            if time.monotonic()>deadline:break
            y,z=Y0[i],Y0[j];M,N=X[i],X[j];Mt,Nt=M0[i],M0[j]
            cap=sum(mi for mi,a,b in zip(m,y,z)if a or b)+deficit
            r=max(rk101(np.concatenate([Mt,Nt],axis=k))for k in range(2))
            if r>cap:proof=dict(reason='quotient-pencil-flattening',side=side,pair=[i,j],rank=r,cap=cap);break
            if cap>min(M.shape):continue
            R=None
            for t in (0,-1,1,-2,2,3):
                if rk101(Mt+t*Nt)==cap:R=M+t*N;break
            if R is None:continue
            J=list(R.rref()[1]);I0=list(R[:,J].T.rref()[1]);assert len(J)==len(I0)==cap
            p=poly_det(M[I0,J],N[I0,J],t0);d=sp.Poly(1,t0)
            for k,mi in enumerate(m):
                if mi and (y[k]or z[k]):d*=sp.Poly(y[k]+t0*z[k],t0)**mi
            q,s=sp.div(p,d)
            if not s.is_zero or q.degree()>deficit:
                proof=dict(reason='quotient-native-divisor',side=side,pair=[i,j],minor=[I0,J],p=str(p.as_expr()),d=str(d.as_expr()));break
            roots=list(sp.roots(q).items())
            if sum(v for u,v in roots)!=q.degree()or any(not u.is_Rational for u,v in roots):continue
            roots=sum(([str(t)]*r for t,r in roots),[])+[None]*(deficit-q.degree())
            F,G0=F0[i],F0[j]
            Xq=[G0 if v is None else F+sp.Rational(v)*G0 for v in roots]
            assert len(Xq)==deficit
            cert.append(dict(side=side,pair=[i,j],minor=[I0,J],p=str(p.as_expr()),d=str(d.as_expr()),q=str(q.as_expr()),roots=roots,
                             eqs=[prim(w)for w in Xq]))
        if proof or time.monotonic()>deadline:break
    R0=[tuple(M0s)];C0=[]
    for p in cert:
        if proof:break
        T=sp.Matrix.hstack(*[F0[j]for j in p['pair']]).T
        eqs=[sp.Matrix([u]) for u in p['eqs']]
        N0=[]
        for leaf in R0:
            for eq in set(itertools.permutations(range(deficit))):
                L0=tuple(M*st((eqs[i]*M).nullspace(),M.cols) for i,M in zip(eq,leaf))
                if all(M.cols and any(T*M) and all(any(v*M)for v in C0)for M in L0):
                    N0.append(L0)
        def key(U):return tuple(tuple(x)for x in U.T.rref()[0].tolist()if any(x))
        R0=list({tuple(map(key,leaf)):leaf for leaf in N0}.values());C0.append(T)
        if not R0:proof=dict(reason='quotient-shared-direction-incompatibility',pencils=len(C0));break
        if len(R0)>512 or time.monotonic()>deadline:break
    leaves=[dict(dims=[U.cols for U in leaf],spaces=list(map(record,leaf)))for leaf in R0]
    print(h,m,len(cert),len(C0),proof,[t['dims']for t in leaves[:8]],flush=True)
    return dict(helpers=h,profile=m,visible_distribution=e['visible_distribution'],proof=proof,pencils=cert,
                paired_leaves=leaves,pencils_processed=len(C0))
out=[]
for e in [z for z in C if z['exclusion']is None and sum(z['visible_distribution'])==2][:a.profiles]:
    if time.monotonic()>deadline:break
    out.append(run(e))
with Path(f'FMM-A1065-second-general-invisible-pencils-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(out),sum(x.get('proof')is not None for x in out),flush=True)
