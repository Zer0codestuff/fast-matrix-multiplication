"""Feed exact scalar samples back to physical constraints on the same invisible factors."""
import argparse,collections,itertools,json,math,random,time,copy
from pathlib import Path
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--tag',required=True);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
D={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C=json.load(open('FMM-A1069-second-two-invisible-subcharts.json'))
Y=json.load(open('FMM-A1074-exact-visible-scalar-removal-base.json'))[0]
def st(L,n):return sp.Matrix.hstack(*L)if L else sp.zeros(n,0)
def read(V):return sp.Matrix(V).applyfunc(sp.Rational)
def write(V):return [[str(x)for x in r]for r in V.tolist()]
def prim(y):
    d=math.lcm(*(int(sp.denom(x))for x in y));Y=[int(d*x)for x in y];g=math.gcd(*Y)
    return tuple(x//(g if next(x for x in Y if x)>0 else -g)for x in Y)
def rk(Z):
    d=math.lcm(*(int(sp.denom(x))for x in Z))
    return flint.nmod_mat([[int(d*x)%103 for x in row]for row in Z.tolist()],103).rank()
def meet(A,B):
    C=st(B.T.nullspace(),B.rows).T*A
    return A*st(C.nullspace(),C.cols)
def run(e):
    m=e['profile'];h=e['helpers'];E=D[tuple(h)];L=sp.Matrix(E['lines']);n=L.rows;d=L.cols
    U,V,W=[sp.Matrix([F[k][i]for i in I+h])for k in 'uvw'];U,V,W=[z[:,list(z.rref()[1])]for z in (U,V,W)]
    assert V.cols==d
    G={j:[read(B[0]),L[j,:].T,read(B[1])]for j in range(n)if m[j]for B in [e['native_bases'][str(j)]]}
    for i,b in enumerate(e['external_bases']):G[n+i]=list(map(read,b))
    u,_,w=G[n];assert u.cols==w.cols==1
    del G[n]
    def direct(f):return U.T*sp.diag(*(V*f))*W
    fs=sp.Matrix.vstack(*[read(x['f'])for x in Y['constraints']])
    v=sp.Matrix([sp.Rational(x['gamma'])for x in Y['constraints']])
    assert fs.rank()==fs.rows==len(v)
    small=[direct(fs[j,:].T)-v[j]*u*w.T for j in range(fs.rows)]
    sk=fs.rows;prior={j:list(z)for j,z in G.items()}
    active_max={j:m[j]if j<n else 1 for j in G}
    S={};pts=set()
    labs={j:fs* R[1] for j,R in G.items()}
    def add(x):
        if any(x):pts.add(prim(x))
    for j in range(sk):add(sp.eye(sk)[:,j])
    for i0 in range(sk):
      for g in itertools.combinations(labs,i0):
        B=st([labs[j]for j in g],sk)
        for v1 in B.T.nullspace():add(v1)
    for i in range(72):add([rng.randrange(-2,3)for x in range(sk)])
    P=list(pts)
    P.sort(key=lambda x:(sum(active_max[j]for j,T in labs.items()if any(sp.Matrix(1,len(x),x)*T)),sum(abs(z)for z in x),x))
    def panel(ids):return sp.Matrix([P[j]for j in ids])
    panels=list(itertools.chain(itertools.combinations(range(len(P)),1),itertools.combinations(range(min(85,len(P))),2)))
    pool=[]
    for j in panels:
        R=panel(j);a0=[m for m,T in labs.items()if any(R*T)];cap=sum(active_max[j]for j in a0)
        if cap>max(U.cols,W.cols):continue
        pool.append((cap,j,R,a0))
    pool.sort(key=lambda z:(z[0],len(z[1]),z[1]))
    cert=[];useful=[];memo={};proof=None;counts=collections.Counter()
    def apply(A,j,k,B,meta):
        old=A[j][k];b=meet(old,B)
        if b.cols<old.cols:
            A[j][k]=b;counts['confinements']+=1
            if b.cols<active_max[j]:return dict(reason='confined-dimension',group=j,axis=k,meta=meta)
        return None
    for _ in range(2):
      for _cap,j,R,act0 in pool:
        if time.monotonic()>deadline:break
        # The same projection also tracks any middle confinement learned below.
        act=[j for j,T in G.items()if any(R*fs*T[1])];cap=sum(active_max[j]for j in act)
        for k in (0,2):
            key=j,k
            if key not in memo:
                B0=[]
                for x in R.tolist():
                    M=sum((a*Z for a,Z in zip(x,small)if a),sp.zeros(U.cols,W.cols))
                    B0.append(M if k==0 else M.T)
                T=sp.Matrix.hstack(*B0);memo[key]=[rk(T),T,None,None]
            r,T,B,N=memo[key]
            counts['tests']+=1
            if r>cap:proof=dict(reason='scalar-panel-rank',panel=write(R),side=k,rank=r,cap=cap,active=act);break
            if r!=cap:continue
            if B is None:
                B=st(T.columnspace(),T.rows);N=st(T.nullspace(),T.cols).T
                memo[key][2:]=[B,N]
            cert.append(dict(panel=write(R),side=k,cap=cap,active=act));meta=len(cert)-1
            cprev=counts['confinements']
            for z in act:
                proof=apply(G,z,k,B,meta)
                if proof:break
                if G[z][1].cols==1:
                    X=N*sp.kronecker_product(R*fs*G[z][1],sp.eye(T.cols//R.rows))
                    proof=apply(G,z,2-k,st(X.nullspace(),X.cols),meta)
                elif G[z][2-k].cols==1:
                    X=N*sp.kronecker_product(R*fs,G[z][2-k])
                    proof=apply(G,z,1,st(X.nullspace(),X.cols),meta)
                if proof:break
            if counts['confinements']!=cprev:useful.append(meta)
            if proof:break
        if proof:break
      if proof:break
    print(e['subchart'],len(P),len(pool),dict(counts),proof,[([z.cols for z in prior[j]],[z.cols for z in G[j]])for j in G if j>=n],flush=True)
    return dict(helpers=h,profile=m,subchart=e['subchart'],visible_distribution=e['visible_distribution'],counts=dict(counts),proof=proof,
        certificates=cert,useful=useful,initial={j:list(map(write,z))for j,z in prior.items()},final={j:list(map(write,z))for j,z in G.items()})
e=next(z for z in C if z['subchart']==0)
out=run(e)
with Path(f'FMM-A1082-visible-scalar-feedback-useful-{a.tag}.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',int(bool(out['proof'])),flush=True)
