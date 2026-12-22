"""Count native C14 slots killed by L plus two further coordinates in one mode."""
from pathlib import Path
import itertools as it,json,sys
dim=int(sys.argv[1])
import sympy as sp
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
def fmt(A):return [[str(v)for v in r]for r in A.tolist()]
_,S=read('FMM-A1457-full-r153-core-variant-0.json');R=S[-14:]
A=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text());L=dict(A['formula'][0][2]);P=marginal_pivots(tensor(R));Z=[]
for h in range(3):
    v=sp.Matrix([sp.Rational(L.get(i,0))for i in P[h]])
    if h==2:v=-v
    k=next(k for k,u in enumerate(v)if u)
    B=sp.Matrix.hstack(*(sp.eye(9)[:,j]for j in range(9)if j!=k),v)
    U=(B.inv()*sp.Matrix(9,14,lambda i,j:sp.Rational(R[j][h].get(P[h][i],0))))[:8,:]
    best=0;worst={}
    for I in it.combinations(range(14),dim):
       W=sp.Matrix.hstack(*(U[:,i]for i in I));# plane in 8-coordinate quotient
       if W.rank()!=dim:continue
       K=sp.Matrix.hstack(*W.T.nullspace()).T
       Q=K*U
       z=tuple(i for i in range(14)if not any(Q[:,i]))
       if len(z)>best:best=len(z);worst={}
       if len(z)==best:worst[z]=fmt(W)
    print(h,best,len(worst),flush=True)
    Z.append(dict(h=h,maxloss=best,maximal=[[k,v]for k,v in worst.items()]))
with Path(f'FMM-A1696-native-same-axis-dimension-{dim+1}-occupancy.json').open('x')as file:json.dump(Z,file,indent=2)
