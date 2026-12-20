"""Recover entire paid native cohorts, including weights, from saturated physical pencils."""
import argparse,collections,itertools,json,math,time
from pathlib import Path
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--index',type=int,required=True);p.add_argument('--exterior',type=int,default=3);p.add_argument('--atlas',required=True)
p.add_argument('--tag',required=True);p.add_argument('--seconds',type=int,default=80);p.add_argument('--limit',type=int,default=16);a=p.parse_args()
deadline=time.monotonic()+a.seconds
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json')); I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
E=json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))[a.index];h=E['helpers'];slots=I+h
D=E['cuts']; L=sp.Matrix(E['lines']);n=L.rows
Z=[sp.Matrix([F[k][i]for i in slots])for k in 'uvw'];U,V,W=[M[:,list(M.rref()[1])]for M in Z];assert V.cols==L.cols
def prim(x):
    g=math.gcd(*x)*(1 if next(u for u in x if u)>0 else -1)
    return g,tuple(int(z)//g for z in x)
def st(M,n):return sp.Matrix.hstack(*M)if M else sp.zeros(n,0)
def write(M):return [[str(x)for x in r]for r in M.tolist()]
seed=list(L.T.rref()[1]);B0=L[seed,:].inv()
orig={j:[] for j in range(n)};lookup={tuple(z):j for j,z in enumerate(L.tolist())}
for i,t in enumerate(slots):
    a0,z=prim(V[i,:]);orig[lookup[z]].append((t,a0*U[i,:].T*W[i,:]))
C=[];Y=[];A=[]
for p0 in D:
    z=dict(zip(p0['J'],p0['y']));y=sp.Matrix([z.get(j,0)for j in range(n)]);f=B0*y[seed,:];assert L*f==y
    M=U.T*sp.diag(*(V*f))*W
    C.append(M);Y.append(list(map(int,y)));A.append(np.array(M.tolist(),dtype=np.int64)%103)
def mr(X):
    return flint.nmod_mat((X%103).tolist(),103).rank()
def run(m):
    ext=a.exterior;assert sum(m)+ext==18;stats=collections.Counter();proof=None;cert=[];matched=set();previous={}
    order=[]
    for j,k in itertools.combinations(range(len(D)),2):
        groups=[i for i in range(n)if m[i]and (Y[j][i]or Y[k][i])]
        cap=sum(m[i]for i in groups)+ext
        if cap<=min(U.cols,W.cols):order.append((cap,j,k,groups))
    order.sort(key=lambda t:t[:3])
    for cap,j,k,groups in order:
        if time.monotonic()>deadline:break
        stats['scanned']+=1
        t=None
        for g in (0,-1,1,2,-2,3):
            r=mr(A[j]+g*A[k])
            if r>cap:proof=dict(reason='physical-rank',pair=[j,k],t=g,rank=r,cap=cap);break
            if r==cap:t=g;break
        if proof:break
        if t is None:continue
        X=C[j]+t*C[k];J=list(X.rref()[1]);S=list(X[:,J].T.rref()[1]);assert len(J)==len(S)==cap
        B=X[S,J];N=C[k][S,J];M=N*B.inv();stats['saturated']+=1
        H=collections.defaultdict(list)
        for i in groups:
            b=Y[j][i]+t*Y[k][i]
            if not b:
                proof=dict(reason='active-native-vanishes-at-full-rank',pair=[j,k],t=t,cohort=i,minor=[S,J]);break
            H[sp.Rational(Y[k][i],b)].append(i)
        if proof:break
        for l,G in H.items():
            R=M-l*sp.eye(cap)
            nspace=R.nullspace();expected=sum(m[i]for i in G)
            if len(nspace)<expected:
                proof=dict(reason='native-slope-multiplicity',pair=[j,k],t=t,minor=[S,J],slope=str(l),cohort=G,
                           required=expected,observed=len(nspace));break
            if len(nspace)!=expected or len(G)!=1:continue
            K=st(nspace,cap);Q=st(R.columnspace(),cap);P=K.row_join(Q)
            if not P.det():
                proof=dict(reason='not-semisimple-native-slope',pair=[j,k],t=t,minor=[S,J],slope=str(l),cohort=G);break
            e=G[0];b=Y[j][e]+t*Y[k][e]
            R0=X[:,J]*B.inv()*K*P.inv()[:expected,:]*X[S,:]/b
            stats['exact_cohort_recoveries']+=1
            q=dict(pair=[j,k],t=t,minor=[S,J],slope=str(l),cohort=e,rank_budget=expected,factor=write(R0))
            if e in previous:
                if R0!=previous[e][0]:
                    proof=dict(reason='different-physical-cohort',first=previous[e][1],second=q);break
                continue
            previous[e]=(R0,q);cert.append(q)
            H0=[(s0,A0)for s0,A0 in orig[e]if s0 in h]
            for O in itertools.combinations(H0,expected):
                if sum((a0 for _,a0 in O),sp.zeros(U.cols,W.cols))==R0:
                    matched.update(g[0]for g in O);q['native_helpers']=[g[0]for g in O]
        if proof or matched:break
    print(m,dict(stats),proof and proof['reason'],sorted(matched),flush=True)
    return dict(helpers=h,profile=m,counts=dict(stats),proof=proof,cohorts=cert,reconstructed_helpers=sorted(matched))
M=[list(map(int,l.split()[1:]))for l in Path(a.atlas).read_text().splitlines()if l.startswith('CAPACITY ')]
if a.index==1:
    M.sort(key=lambda v:tuple(v)!=tuple([1,1,0,2,1,1,1,1,1,0,1,1,1,1,1,1]))
out=[]
for m in M[:a.limit]:
    if time.monotonic()>deadline:break
    out.append(run(m))
with Path(f'FMM-A1095-cohorts-{a.index}-{a.exterior}-{a.tag}.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(out),sum(bool(z['proof'])for z in out),sum(bool(z['reconstructed_helpers'])for z in out),flush=True)
