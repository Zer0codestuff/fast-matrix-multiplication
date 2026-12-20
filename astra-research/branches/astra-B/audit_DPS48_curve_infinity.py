"""Resolve termwise finite projective endpoints and exact pair kernels."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
import json
from audit_DPS48_curve_pair_minors import projector
from audit_DPS48_curve_pair_poles import valuation
from scout_DPS48_mixed_intertwiner import load
from slp_tools import tensor_ok
from flint import fmpq,fmpq_mat
from install_E51_column_aggregate import normalize
from E35_odd_triangle_star_potential_materialize import verify
def vv(w,n):return [a[-1]/b[-1]if a and len(b)-len(a)==n else F(0)for a,b in w]
def mat(T):return fmpq_mat([[fmpq(w.numerator,w.denominator)for w in X]for X in T])
def run():
    out=[]
    for name,W in [projector(),*load()]:
        Z=[];R=[]
        for i,T in enumerate(W):
            E=[valuation(Q,None)for Q in T];R.append(sum(E))
            Q=[vv(W,k)for W,k in zip(T,E,strict=True)];Z.append(Q)
        poles=[i for i,j in enumerate(R)if j<0]
        if poles:
            print(name,'projective poles',len(poles));out.append(dict(curve=name,poles=poles));continue
        X=[Q for r,Q in enumerate(Z)if R[r]==0]
        A,B,C=[list(V)for V in zip(*X,strict=True)];assert tensor_ok(A,B,list(zip(*C,strict=True)))==[0,0,0]
        rank=[]
        for a,b in ((A,B),(A,C),(B,C)):
            rank.append(mat([[u[i]*v[j]for u,v in zip(a,b,strict=True)]for i,j in product(range(16),repeat=2)]).rank())
        Y=[]
        for AA,BB,CC in X:
            C0=[CC[4*(i%4)+i//4]for i in range(16)]
            D=[normalize({i:w for i,w in enumerate(Q)if w})for Q in (AA,BB,C0)]
            Y.append((D[0][0]*D[1][0]*D[2][0],tuple(tuple(X0)for k,X0 in D)))
        E=dict(curve=name,products=len(X),pair_ranks=rank,physical=verify((4,4,4),Y,f'DPS201-B-CURVE-INFINITY-{name[0]}-{name[1]}',[set(),set(),set()]))
        print(E,flush=True);out.append(E)
    Path('DPS48-CURVE-INFINITY-EXACT.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run()
