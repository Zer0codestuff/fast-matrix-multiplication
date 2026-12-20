"""Enumerate exact exterior visibility profiles and prepare constrained construction."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=1)
p.add_argument('--seconds',type=int,default=70);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
s=Path('fmm_a974_two_external_cocircuit_occupancy.py').read_text();exec(s[s.index('def rk('):s.index('def run(')])
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C0={tuple(z['helpers']):z for z in json.load(open('FMM-A1002-projection-koszul-cuts-e3-offset2.json'))}
H=json.load(open('FMM-A1039-capacity-atlas-quotients-offset2.json'))
V={(tuple(z['helpers']),tuple(z['profile']))for z in json.load(open('FMM-A1014-independent-invisible-exterior-A1099.json'))if z['verified']}
def st(V,r):
    return sp.Matrix.hstack(*V)if V else sp.zeros(r,0)
def record(M):
    return [[str(x)for x in r]for r in M.tolist()]
def verify(E,H):
    ax=E['axis'];u,v=[k for k in range(3)if k!=ax];T=compact(I+E['helpers'])
    L=[tuple(x)for x in E['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
    W=sp.Matrix(L);assert W.rank()==W.cols
    Z=[sp.zeros(len(T[0][u]),len(T[0][v]))for j in L]
    for t in T:
        v0=list(t[ax]);f=math.gcd(*v0)*(1 if next(x for x in v0 if x)>0 else -1)
        Z[S[tuple(x//f for x in v0)]]+=f*sp.Matrix(t[u])*sp.Matrix(t[v]).T
    X=[sum((c*Z[j] for j,c in zip(p['J'],p['y'])),sp.zeros(*Z[0].shape))for p in E['cuts']]
    Y=[sp.Matrix([dict(zip(p['J'],p['y'])).get(i,0)for i in range(n)])for p in E['cuts']]
    m=H['profile'];r=H['modals'][0];e=18-sum(m);dc,dr=Z[0].shape
    qdim=len(H['quotient_functionals'])
    if '0'not in H['independent_outside_axes']:return []
    Q0=sp.Matrix.hstack(*[sp.Matrix(v).applyfunc(sp.Rational)for v in H['quotient_functionals']]).T
    K=st(Q0.nullspace(),W.cols)
    U0,W0=[sp.Matrix(K).applyfunc(sp.Rational)for K in H['physical_uw_spaces']]
    if r==1:
        G=[dict(U=record(U0),W=record(W0),quotient_weights=['1'],multiplicity=1)]
    else:
        G=H['groups'];assert sum(z['multiplicity']for z in G)==r
    def func(f):
        M=sum((c*z for c,z in zip(W*f,Z)if c),sp.zeros(dc,dr))
        return M,W*f
    # Panellist independent of branches, plus exact quotient functionals.
    F0=[list(map(lambda x:sp.Rational(x),x))for x in Q0.tolist()]
    P=[]
    for f in F0:
        Xf,Yf=func(sp.Matrix(f));P.append((Xf,Yf,sp.Matrix(f)))
    for i,p in enumerate(E['cuts']):
        f=W.gauss_jordan_solve(Y[i])[0];P.append((X[i],Y[i],f))
    for f,g in itertools.combinations(F0,2):
        for t in (-1,1):
            w=sp.Matrix(f)+t*sp.Matrix(g);Xf,Yf=func(w);P.append((Xf,Yf,w))
    PF=[[(i,)]for i in range(len(P))]
    for z in C0[tuple(E['helpers'])]['cuts']:
        if len(z['J'])<=3:PF.append([tuple(i+qdim for i in z['J'])])
    panels=sorted(set(t[0]for t in PF),key=lambda j:(len(j),j))
    ranks={}
    bases={}
    active_cache={}
    ans=[]
    for k in itertools.product(*(range(z['multiplicity'],e+1)for z in G)):
        if sum(k)>e:continue
        if H['forced_visible_count']is not None and sum(k)!=H['forced_visible_count']:continue
        R=[];modes=[]
        for count,g in zip(k,G):
            w=sp.Matrix(g['W']).applyfunc(sp.Rational);u=sp.Matrix(g['U']).applyfunc(sp.Rational)
            q=sp.Matrix(g['quotient_weights']).applyfunc(sp.Rational)
            a=Q0.gauss_jordan_solve(q)[0];a=a.subs({v:0 for v in a.free_symbols})
            for _ in range(count):
                R.append([u if count==g['multiplicity'] else sp.eye(dc),K.row_join(a),w]);modes.append('visible')
        for _ in range(e-sum(k)):
            R.append([sp.eye(dc),K,sp.eye(dr)]);modes.append('invisible')
        C={j:[sp.eye(dc),sp.eye(dr)]for j in range(n)if m[j]}
        grade=None;log=[];b=0
        # First use W-visible spans, which are known exactly from the
        # independently checked projected exterior pencil.
        A=st(W0.T.nullspace(),W0.rows)
        if sum(k)==e:
            for J1 in panels[:110]:
                cap=sum(mi for j,mi in enumerate(m)if any(P[t][1][j]for t in J1))
                if rk(sp.Matrix.hstack(*(P[t][0]*A for t in J1)))>cap:
                    grade=dict(reason='no-invisible-projected-rank',panel=J1);break
        # Propagate pure-mode spaces where *this branch* saturates.
        for _ in range(2):
            if grade:break
            old=[list(z)for z in R]
            for J1 in panels[:300]:
                if time.monotonic()>deadline:break
                active=[j for j,mi in enumerate(m)if mi and any(P[t][1][j]for t in J1)]
                ext=[j for j,z in enumerate(R)if any(any(P[t][2].T*z[1])for t in J1)]
                cap=sum(m[j]for j in active)+len(ext)
                for side in range(2):
                    key=(J1,side)
                    if key not in ranks:
                        K0=sp.Matrix.hstack(*(P[t][0]if side==0 else P[t][0].T for t in J1));ranks[key]=(rk(K0),K0)
                    r0,K0=ranks[key]
                    if r0>cap:grade=dict(reason='branch-projection-rank',panel=J1,side=side,cap=cap,rank=r0);break
                    if r0!=cap:continue
                    log.append([J1,side]);B=bases.get(key)
                    if B is None:B=bases[key]=st(K0.columnspace(),K0.rows)
                    for j in active:
                        C[j][side]=meet(C[j][side],B)
                        if C[j][side].cols<m[j]:grade=dict(reason='native-column-dimension',group=j,panel=J1,side=side);break
                    if grade:break
                    for j in ext:
                        t=0 if side==0 else 2
                        R[j][t]=meet(R[j][t],B)
                        if not R[j][t].cols:grade=dict(reason='exception-column-dimension',group=j,panel=J1,side=side);break
                    if grade:break
                if grade:break
            if old==R:break
        rec=dict(helpers=E['helpers'],profile=m,visible_distribution=k,external_modes=modes,
                 external_bases=[[record(A0)for A0 in z]for z in R],native_bases={str(j):[record(A0)for A0 in z]for j,z in C.items()},
                 tight=log,exclusion=grade)
        print(E['helpers'],m,k,[list(map(lambda X:X.cols,z))for z in R],len(log),grade,flush=True)
        ans.append(rec)
    return ans
out=[]
for E in H:
    if time.monotonic()>deadline:break
    j=tuple(E['helpers'])
    if E['helpers']not in R or (j,tuple(E['profile']))in V:continue
    out.extend(verify(D0[j],E))
with Path(f'FMM-A1101-visible-exterior-branches-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(out),sum(x['exclusion']is not None for x in out),flush=True)
