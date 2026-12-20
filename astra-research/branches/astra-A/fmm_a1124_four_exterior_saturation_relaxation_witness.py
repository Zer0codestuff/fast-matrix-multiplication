"""Finite witness for what all one-axis saturation and simultaneous independence can establish."""
import argparse,collections,itertools,json,math,random,time
from pathlib import Path
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--tag',required=True);p.add_argument('--trials',type=int,default=48);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json')); I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
E=next(z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))if z['helpers']==[17,236,243,248,249])
CC=next(z for z in json.load(open('FMM-A1002-projection-koszul-cuts-e3-offset0.json'))if z['helpers']==E['helpers'])
B=json.load(open('FMM-A1093-geometry-1-4-batch1.json'))[0]['unknown']
h=E['helpers'];raw=I+h;L=sp.Matrix(E['lines']);n=L.rows;d=L.cols
U,V,W=[sp.Matrix([F[k][i]for i in raw])for k in 'uvw'];U,V,W=[Z[:,list(Z.rref()[1])]for Z in (U,V,W)]
assert V.cols==d
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def write(M):return [[str(x)for x in r]for r in M.tolist()]
def st(M,n):return sp.Matrix.hstack(*M)if M else sp.zeros(n,0)
def mod(X,q=103):
    if not X.cols:return np.zeros((X.rows,0),dtype=np.int64)
    return np.array([[int(sp.numer(x))*pow(int(sp.denom(x))%q,-1,q)%q for x in row]for row in X.tolist()],dtype=np.int64)
def rk(Z,q=103):
    return flint.nmod_mat((Z%q).tolist(),q).rank()
def xm(Z):
    z=flint.fmpz_mat(Z.T.tolist());M,k=z.nullspace()
    return sp.Matrix([[int(M[i,j])for i in range(Z.shape[0])]for j in range(k)])if k else sp.zeros(0,Z.shape[0])
sel=list(L.T.rref()[1]);L0=L[sel,:].inv()
D=[];DF=[]
for g in E['cuts']:
    q=dict(zip(g['J'],g['y']));f=L0*sp.Matrix([q.get(j,0)for j in sel])
    DF.append(f)
    D.append(np.array((U.T*sp.diag(*(V*f))*W).tolist(),dtype=np.int64))
counts=collections.Counter()
A=[]
for i,p0 in enumerate(CC['cuts']):
    J=p0['J']
    for k in (0,1):
        X=np.hstack([D[j]if k==0 else D[j].T for j in J])
        # Exact ordinary ranks, even where the stored lower bound came from a different map.
        rank=flint.fmpz_mat(X.tolist()).rank()
        A.append((i,k,p0['sup'],rank,X))
orig=[sum(1 for v in V.tolist()if sp.Matrix(v).row_join(sp.Matrix(L[j,:].tolist()[0])).rank()==1)for j in range(n)]
B=sorted(B,key=lambda m:(sum(abs(u-v)for u,v in zip(m,orig)),-sum(x>0 for x in m),m))
outer=4;answer=None;cache={}
for m in B:
    if time.monotonic()>deadline:break
    counts['models']+=1
    assert sum(m)==14
    S=[];too_low=False
    for i,k,J,r,X in A:
        cap=sum(m[j]for j in J)+outer
        if r>cap:too_low=True;break
        if r!=cap:continue
        S.append((i,k,[j for j in J if m[j]]+[n],r,X))
    if too_low:continue
    M={(j,k):[]for j in range(n+1)for k in (0,1)}
    for i,k,J,r,X in S:
        K=cache.get((i,k))
        if K is None:K=cache[i,k]=xm(X)
        for j in J:M[j,k].append(K)
    active=[j for j in range(n)if m[j]]+[n];D0=(U.cols,W.cols);V0={}
    for j in active:
      for k in (0,1):
        Z=sp.Matrix.vstack(*M[j,k])if M[j,k]else sp.zeros(0,D0[k])
        V0[j,k]=st(Z.nullspace(),D0[k])
    if any(v.cols<(m[j]if j<n else outer)for (j,k),v in V0.items()):continue
    counts['confinement_feasible']+=1
    for rep in range(a.trials):
        W0={}
        for (j,k),M in V0.items():
            b=m[j]if j<n else outer
            c=sp.Matrix(M.cols,b,[rng.randrange(-9,10)for _ in range(M.cols*b)])
            W0[j,k]=M*c
        try:X0={k:mod(M)for k,M in W0.items()}
        except ValueError:continue
        if any(rk(np.hstack([X0[j,k]for j in J]))!=r for i,k,J,r,X in S):continue
        counts['witnessed']+=1
        Y0=[]
        for _ in range(500):
            v=sp.Matrix([rng.randrange(-5,6)for _ in range(d)])
            if any(v) and all(v.row_join(L[j,:].T).rank()==2 for j in range(n)) and all(any((DF[t].T*v)[0]for t in CC['cuts'][i]['J'])for i,k,J,r,X in S):
                Y0.append(v)
            if len(Y0)==outer:break
        if len(Y0)!=outer:continue
        answer=dict(helpers=h,profile=m,exterior=outer,proved_rank_inequalities=len(A),verified_saturations=len(S),
                    spaces={str(j):[record for record in [write(V0[j,k])for k in (0,1)]]for j in active},
                    factors={str(j):[write(W0[j,k])for k in (0,1)]for j in active},
                    generic_exterior_middle=[write(v)for v in Y0],
                    panels=[dict(index=i,side=k,active=J,cap=r)for i,k,J,r,X in S])
        break
    if answer is not None:break
out=dict(helpers=h,counts=dict(counts),witness=answer)
with Path(f'FMM-A1124-four-exterior-relaxation-{a.tag}.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
print(dict(helpers=h,counts=dict(counts),profile=None if answer is None else answer['profile'],
           saturated=None if answer is None else answer['verified_saturations']),flush=True)
