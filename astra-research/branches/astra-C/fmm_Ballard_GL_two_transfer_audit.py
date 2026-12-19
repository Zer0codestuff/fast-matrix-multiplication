"""Audit the three GL2-transfer representatives independently, exact mod p."""
from pathlib import Path
from itertools import product,combinations
import argparse, json, math
from sympy import Matrix
from fmm_ballard_standard_cyclic_two_fixed import seed
import numpy as np
P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
F,U=seed();terms=[]
for w in range(3):
    for v in U[3:]:
        terms.append([v[(j-w)%3].tolist() for j in range(3)])
assert len(terms)==12
rr=json.loads(Path('C-FMM-248-Ballard-GL2-transfer-scout.json').read_text())
O=[]
for R in rr:
 S=terms+[R['factors']];W=R['witness'];m=W['mode'];p=W['order'];mod=W['prime']
 A,B,C=[Matrix([v[(j+m)%3] for v in S]).T for j in range(3)]
 P0,Q,L=W['selected_coordinates']
 Aa=Matrix(W['weights'])*A[P0,:];Bb=B[Q,:];Cc=C[L,:]
 n,b,c=Aa.rows,Bb.rows,Cc.rows
 X=list(combinations(range(n),p));Y=list(combinations(range(n),p+1))
 T={(i,j,k):sum(Aa[i,s]*Bb[j,s]*Cc[k,s] for s in range(13)) for i,j,k in product(range(n),range(b),range(c))}
 K=np.zeros((len(Y)*c,len(X)*b),dtype=np.int64)
 for q,res in enumerate(Y):
  for i,src in enumerate(X):
    if not set(src).issubset(res):continue
    z=(set(res)-set(src)).pop();sign=(-1)**sum(t<z for t in src)
    for u,v in product(range(b),range(c)):
        K[q*c+v,i*b+u]=int(sign*T[z,u,v])%mod
 rank=0
 for j in range(K.shape[1]):
    u=next((k for k in range(rank,K.shape[0]) if K[k,j]),None)
    if u is None:continue
    K[[rank,u]]=K[[u,rank]]
    K[rank,j:]=K[rank,j:]*pow(int(K[rank,j]),-1,mod)%mod
    K[rank+1:,j:]=(K[rank+1:,j:]-K[rank+1:,j,None]*K[rank,j:][None,:])%mod
    rank+=1
 assert rank==W['rank_mod_prime'] and rank>12*math.comb(n-1,p)
 O.append(dict(case=R['case'],koszul_rank=rank,threshold=12*math.comb(n-1,p),projection=(n,b,c),p=p))
 print(O[-1],flush=True)
Path(a.out).write_text(json.dumps(O,indent=2))
