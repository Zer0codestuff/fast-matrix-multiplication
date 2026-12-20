"""Use joint row/column ranks of a shared binary pencil, not just individual cubic minors."""
import argparse,itertools,json,random,time
from pathlib import Path
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--trials',type=int,default=900);p.add_argument('--tag',required=True)
p.add_argument('--input',required=True);p.add_argument('--indices',type=int,nargs='+',required=True);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
Z=json.load(open('FMM-A1111-expanded-cross-packet-bank-1.json'));B=Z['bank'];d0,d1=map(len,B[0]);Q=json.load(open(a.input))['candidates']
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def write(M):return [[str(x)for x in r]for r in M.tolist()]
def mod(M,p=103):return np.array([[int(sp.numer(x))*pow(int(sp.denom(x))%p,-1,p)%p for x in row]for row in M.tolist()],dtype=np.int64)
def rk(Z):return flint.nmod_mat((Z%103).tolist(),103).rank()
def ann(side,J):
    M=flint.fmpz_mat([B[j][side]for j in J]);U,r=M.nullspace()
    Q=sp.Matrix([[int(U[i,j])for i in range(U.nrows())]for j in range(r)])if r else sp.zeros(0,(d0,d1)[side])
    return Q
out=[]
for ix in a.indices:
    e=Q[ix];J=e['bank_indices'];G0,G1=map(read,(e['missing_slice'],e['second_missing_slice']));vm,wm=map(mod,(G0,G1))
    proof=None;best=-1;stats=0;seen=set()
    for _ in range(a.trials):
        if time.monotonic()>deadline:break
        I=tuple(sorted(rng.sample(J,rng.choice((7,8,9,10,11,12)))));K=tuple(v for v in J if v not in I)
        if I in seen:continue
        seen.add(I)
        A,B0=ann(0,I),ann(1,K)
        if not A.rows or not B0.rows:continue
        stats+=1
        P,Q0=mod(A),mod(B0)
        M=P@vm@Q0.T%103;N=P@wm@Q0.T%103
        u,w=rk(np.hstack([M,N])),rk(np.vstack([M,N]))
        r=max(rk(M+t*N)for t in range(4))
        best=max(best,u+w-r)
        if u+w-r<=3:continue
        G,H=A*G0*B0.T,A*G1*B0.T;bound=u+w-4
        if bound<0:continue
        sample=[(G+t*H).rank()for t in range(bound+2)]
        if max(sample)>bound:continue
        proof=dict(split_A_bank_indices=I,left=write(A),right=write(B0),u_rank=u,w_rank=w,normal_rank_upper=bound,sample_ranks=sample)
        break
    z=dict(index=ix,helpers=Z['helpers'],test=stats,max_modular_pressure=best,proof=proof)
    print(z,flush=True);out.append(z)
with Path(f'FMM-A1155-spare-projected-pencil-rank-budget-{a.tag}.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write(chr(10))
