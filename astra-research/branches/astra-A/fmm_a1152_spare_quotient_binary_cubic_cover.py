"""Three outsiders with a spare quotient direction: shared binary quadratic and cubic tests."""
import argparse,functools,itertools,json,random,time
from pathlib import Path
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--trials',type=int,default=180)
p.add_argument('--start',type=int,default=0);p.add_argument('--end',type=int,default=5000);p.add_argument('--tag',required=True)
p.add_argument('--input',default='FMM-A1153-fast-spare-two-missing-slices-1.json');a=p.parse_args()
deadline=time.monotonic()+a.seconds
Z=json.load(open('FMM-A1111-expanded-cross-packet-bank-1.json'));B=Z['bank'];d0,d1=map(len,B[0])
X=json.load(open(a.input));C=X['candidates'];t=sp.symbols('s')
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def write(M):return [[str(x)for x in r]for r in M.tolist()]
def mod(M,p=103):return np.array([[int(sp.numer(x))*pow(int(sp.denom(x))%p,-1,p)%p for x in row]for row in M.tolist()],dtype=np.int64)
@functools.lru_cache(maxsize=3800)
def ann(side,J):
    M=flint.fmpz_mat([B[j][side]for j in J]);U,r=M.nullspace()
    Q=[[int(U[i,j])for i in range(U.nrows())]for j in range(r)]
    return Q,np.array([[x%103 for x in row]for row in Q],dtype=np.int64).reshape(r,(d0,d1)[side])
def det(X):
    if len(X)==2:return X[0][0]*X[1][1]-X[0][1]*X[1][0]
    return (X[0][0]*(X[1][1]*X[2][2]-X[1][2]*X[2][1])-X[0][1]*(X[1][0]*X[2][2]-X[1][2]*X[2][0])
        +X[0][2]*(X[1][0]*X[2][1]-X[1][1]*X[2][0]))
def coeff(M,N,I,J):
    r=len(I);out=[0]*(r+1)
    for K in range(1<<r):
        out[K.bit_count()]+=det([[(N if K>>i&1 else M)[x,y]for i,y in enumerate(J)]for x in I])
    return out
def cap(g,inf):return (g.sqf_part().degree()+int(inf))if g is not None else 99
def verify(j):
    U=C[j];I=tuple(U['bank_indices']);assert len(I)==17
    V,W=map(read,(U['missing_slice'],U['second_missing_slice']));vm,wm=map(mod,(V,W))
    rng=random.Random(277173+317*j)
    g={2:None,3:None};inf={2:True,3:True};tries=0;tested=set();rows=[];reason=None
    for _ in range(a.trials):
        if time.monotonic()>deadline:break
        J=tuple(sorted(rng.sample(I,rng.choice((7,8,9,10,11,12)))));K=tuple(v for v in I if v not in J)
        if J in tested:continue
        tested.add(J);A,P=ann(0,J);D,Q=ann(1,K)
        if P.shape[0]<2 or Q.shape[0]<2:continue
        tries+=1;G=P@vm@Q.T%103;H=P@wm@Q.T%103;G0=H0=None
        for r in (2,3):
          if cap(g[r],inf[r])<=r-2+(1 if r==3 else 0):continue
          for i in itertools.combinations(range(G.shape[0]),r):
            for j0 in itertools.combinations(range(G.shape[1]),r):
                z=np.array(coeff(G,H,i,j0),dtype=np.int64)%103
                if not np.any(z):continue
                if G0 is None:G0=sp.Matrix(A)*V*sp.Matrix(D).T;H0=sp.Matrix(A)*W*sp.Matrix(D).T
                c=list(map(sp.Rational,coeff(G0,H0,i,j0)))
                pp=sp.Poly(sum(x*t**i for i,x in enumerate(c)),t)
                q=pp.monic() if g[r] is None else sp.gcd(g[r],pp).monic()
                v=inf[r] and not c[-1]
                if q!=g[r] or v!=inf[r]:
                    rows.append(dict(split_A_bank_indices=J,left=A,right=D,minor=[i,j0],degree=r,coefficients=list(map(str,c))))
                    g[r]=q;inf[r]=v
                if cap(g[r],inf[r])<=(0 if r==2 else 2):break
            if cap(g[r],inf[r])<=(0 if r==2 else 2):break
        if cap(g[2],inf[2])==0 and cap(g[3],inf[3])<=2:
            reason='no-rankone-slope-and-at-most-two-ranktwo-slopes';break
    print(j,tries,[cap(g[r],inf[r])for r in (2,3)],reason,flush=True)
    return dict(index=j,bank_indices=I,tries=tries,proof=reason,polynomial=[None if g[r]is None else str(g[r].as_expr())for r in (2,3)],
                infinity=[inf[r]for r in (2,3)],witness_rows=rows)
out=[]
for j in range(a.start,min(len(C),a.end)):
    if time.monotonic()>deadline:break
    out.append(verify(j))
with Path(f'FMM-A1152-three-outside-spare-cover-{a.tag}.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write(chr(10))
print('TOTAL',len(out),sum(bool(z['proof'])for z in out),ann.cache_info(),flush=True)
