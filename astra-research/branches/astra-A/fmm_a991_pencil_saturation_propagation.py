"""Common row/column constraints induced by generic pencil saturation."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--input',required=True);p.add_argument('--tag',required=True)
p.add_argument('--seconds',type=int,default=60);a=p.parse_args()
a.offset=0;a.limit=50;deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
s=Path('fmm_a974_two_external_cocircuit_occupancy.py').read_text();exec(s[s.index('def rk('):s.index('def run(')])
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
def intvec(v):
    D=math.lcm(*(int(sp.denom(x))for x in v));return tuple(int(x*D)for x in v)
def mat(X):
    return sp.Matrix.hstack(*X.columnspace())if any(X)else sp.zeros(X.rows,0)
def run(E):
    m=E['profile'];D=D0[tuple(E['helpers'])];ax=D['axis'];u,v=[k for k in range(3)if k!=ax];T=compact(I+E['helpers'])
    L=[tuple(x)for x in D['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
    W=sp.Matrix(L);assert W.rank()==W.cols
    Z=[sp.zeros(len(T[0][u]),len(T[0][v]))for j in L]
    for t in T:
        v0=list(t[ax]);f=math.gcd(*v0)*(1 if next(x for x in v0 if x)>0 else -1)
        Z[S[tuple(x//f for x in v0)]]+=f*sp.Matrix(t[u])*sp.Matrix(t[v]).T
    P=[i for i in W.T.rref()[1]];V0=W[P,:].inv()
    Fs=set();pent=[]
    for i,z in enumerate(D['cuts']):
        Y=sp.zeros(n,1)
        for j,c in zip(z['J'],z['y']):Y[j]=c
        Fs.add(intvec(V0*Y[P,:]));pent.append(sp.Matrix(intvec(V0*Y[P,:])))
    for p0 in E['pencils']:
        F,G=[pent[i]for i in p0['pair']]
        for t in [-2,-1,1,2,3]:
            Fs.add(intvec(F+t*G))
        for t in p0['roots']:
            if t is not None:Fs.add(intvec(F+sp.Rational(t)*G))
    C=[]
    for f in sorted(Fs):
        v=W*sp.Matrix(f)
        M=sum((w*q for w,q in zip(v,Z)if w),sp.zeros(*Z[0].shape))
        rank=rk(M);S0=[j for j in range(n)if m[j]and v[j]]
        C.append(dict(f=f,rank=rank,S=S0,M=[mat(M),mat(M.T)]))
    R=[]
    for nu,nv,X,Y in E['external_direction_spaces']['leaves']:
        ex=[sp.Matrix(X),sp.Matrix(Y)];j0=[i for i in range(n)if m[i]]+[n,n+1]
        bounds=m+[1,1];dims=[Z[0].rows,Z[0].cols]
        A={j:[sp.eye(w)for w in dims]for j in j0};logs={j:[] for j in j0};tight=[];conflict=None
        trials=[]
        for i,z in enumerate(C):
            a=z['S']+[n+j for j,P0 in enumerate(ex)if any(P0*sp.Matrix(z['f']))]
            cap=sum(bounds[j]for j in a)
            trials.append((i,a,cap))
            if z['rank']>cap:
                conflict=dict(reason='rank',trial=i);break
            if z['rank']!=cap:continue
            tight.append(i)
            for j in a:
                A[j]=[meet(W,V)for W,V in zip(A[j],z['M'])]
                logs[j].append(i)
                if min(U.cols for U in A[j])<bounds[j]:
                    conflict=dict(reason='pencil-space',group=j,spaces=[U.cols for U in A[j]],tight=logs[j]);break
            if conflict:break
        if not conflict:
            for i,V,cap in trials:
                z=C[i]
                for k in range(2):
                    G=[j for j in V if logs[j]]
                    small=[(j,)for j in G]+list(itertools.combinations(G,2))+[tuple(G)]
                    for J in small:
                        d=z['rank']-(cap-sum(bounds[j]for j in J))
                        if d<=0:continue
                        P=mat(sp.Matrix.hstack(*[A[j][k]for j in J]))
                        t=defsum(P,z['M'][k])
                        if t<d:conflict=dict(reason='pencil-quotient',trial=i,groups=J,side=k,need=d,actual=t,deriv=[logs[j]for j in J]);break
                    if conflict:break
                if conflict:break
        print(E['helpers'],[nu,nv],'tight',len(tight),conflict,flush=True)
        R.append(dict(external_spaces=[X,Y],tight=tight,conflict=conflict,
                      factor_dimensions={j:[U.cols for U in A[j]]for j in j0}))
    return dict(helpers=E['helpers'],profile=m,faces=R,
                contraction_records=[dict(f=z['f'],rank=z['rank'],active_native=z['S'])for z in C],
                closed=bool(R) and E['external_direction_spaces']['complete']and all(z['conflict']for z in R))
out=[]
for E in json.load(open(a.input)):
    if time.monotonic()>deadline:break
    if E['exclusion']or not E['external_direction_spaces']:continue
    out.append(run(E))
with Path(f'FMM-A991-pencil-saturation-propagation-{a.tag}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),sum(x['closed']for x in out),flush=True)
