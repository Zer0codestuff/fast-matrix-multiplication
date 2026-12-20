"""Two independent binary minors exclude two cotransverse rank-one slopes."""
import argparse,collections,functools,itertools,json,random,time
from pathlib import Path
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--trials',type=int,default=140)
p.add_argument('--start',type=int,default=0);p.add_argument('--end',type=int,default=5000);p.add_argument('--tag',required=True);a=p.parse_args()
deadline=time.monotonic()+a.seconds
Z=json.load(open('FMM-A1111-expanded-cross-packet-bank-1.json'));B=Z['bank'];d0,d1=map(len,B[0]);ax=1
X=json.load(open('FMM-A1139-near-affine-transverse-flats-1.json'));C=X['candidates']
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def write(M):return [[str(x)for x in r]for r in M.tolist()]
def mod(M,p=103):
    return np.array([[int(sp.numer(x))*pow(int(sp.denom(x))%p,-1,p)%p for x in row]for row in M.tolist()],dtype=np.int64)
@functools.lru_cache(maxsize=4500)
def ann(side,J):
    M=flint.fmpz_mat([B[j][side]for j in J]);U,r=M.nullspace()
    Q=[[int(U[i,j])for i in range(U.nrows())]for j in range(r)]
    return Q,np.array([[x%103 for x in row]for row in Q],dtype=np.int64).reshape(r,(d0,d1)[side])
def coeff(M,N,i,j,k,l):
    return np.array([M[i,k]*M[j,l]-M[i,l]*M[j,k],
            M[i,k]*N[j,l]+N[i,k]*M[j,l]-M[i,l]*N[j,k]-N[i,l]*M[j,k],
            N[i,k]*N[j,l]-N[i,l]*N[j,k]],dtype=np.int64)%103
def exact(ci,cj,P,Q,positions):
    i,j,k,l=positions;M=sp.Matrix(P)*ci*sp.Matrix(Q).T;N=sp.Matrix(P)*cj*sp.Matrix(Q).T
    return sp.Matrix(1,3,[M[i,k]*M[j,l]-M[i,l]*M[j,k],
            M[i,k]*N[j,l]+N[i,k]*M[j,l]-M[i,l]*N[j,k]-N[i,l]*M[j,k],
            N[i,k]*N[j,l]-N[i,l]*N[j,k]])
def verify(j):
    U=C[j];I=tuple(U['bank_indices']);assert len(I)==18
    V,W=map(read,(U['missing_slice'],U['second_missing_slice']));vm,wm=map(mod,(V,W))
    rng=random.Random(277173+317*j)
    first=None;f0=None;proof=None;n=0;tested=set();rets=[]
    for _ in range(a.trials):
        if time.monotonic()>deadline:break
        J=tuple(sorted(rng.sample(I,rng.choice((8,9,10,11,12)))));K=tuple(v for v in I if v not in J)
        if J in tested:continue
        tested.add(J);A,P=ann(0,J);D,Q=ann(1,K)
        if P.shape[0]<2 or Q.shape[0]<2:continue
        n+=1;G=P@vm@Q.T%103;H=P@wm@Q.T%103
        for i,k in itertools.combinations(range(G.shape[0]),2):
          for a0,b in itertools.combinations(range(G.shape[1]),2):
            pos=(i,k,a0,b);g=coeff(G,H,*pos)
            if not np.any(g):continue
            if first is None:
                f0=exact(V,W,A,D,pos);first=g
                s=dict(split_A_bank_indices=J,left=A,right=D,minor=pos,quadratic=write(f0))
                rets.append(s)
                if f0[0,1]**2==4*f0[0,0]*f0[0,2]:
                    proof='one-root-double-binary-minor';break
            elif np.any(np.cross(first,g)%103):
                f1=exact(V,W,A,D,pos)
                assert f0.col_join(f1).rank()==2
                rets.append(dict(split_A_bank_indices=J,left=A,right=D,minor=pos,quadratic=write(f1)))
                proof='rank-two-binary-minors'
                break
          if proof:break
        if proof:break
    print(j,n,proof,flush=True)
    return dict(index=j,bank_indices=I,tries=n,proof=proof,witness_rows=rets)
out=[]
for j in range(a.start,min(len(C),a.end)):
    if time.monotonic()>deadline:break
    out.append(verify(j))
with Path(f'FMM-A1142-two-slope-cover-{a.tag}.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write(chr(10))
print('TOTAL',len(out),sum(bool(z['proof'])for z in out),ann.cache_info(),flush=True)
