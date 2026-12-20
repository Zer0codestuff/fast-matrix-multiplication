"""Look for small rank-four packets with all three physical factor spans ≤3."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
import json,time,sys
from flint import nmod_mat,fmpq_mat,fmpq
from scout_DPS48_F37_curve_arithmetic import ref
from scout_DPS48_five_chart_arithmetic import A,B,C,evaluate
from slp_tools import tensor_ok
p=65521
def fm(z):return z.numerator*pow(z.denominator,-1,p)%p
def ff(z):return fmpq(z.numerator,z.denominator)
def pack(V):
    Q=[[list(map(fm,U))for U in W]for W in V];D=[]
    all0=list(combinations(range(48),4));T=all0
    for a,M in enumerate(Q):
        S=[]
        for I in T:
            if nmod_mat([M[i]for i in I],p).rank()<4:S.append(I)
        T=S;D.append(len(S))
    Z=[]
    for I in T:
        A=[fmpq_mat([[ff(x)for x in V[a][i]]for i in I]).rank() for a in range(3)]
        if max(A)<=3:Z.append(dict(slots=I,span=A))
    return D,Z
def main():
    H=json.loads(Path('DPS48-FIVE-PARAMETER-CHART-EXACT.json').read_bytes());R=[(F(0),F(0),F(0),F(0),F(1))]
    R.extend(tuple(F(v)for v in Q['parameters'])for Q in H['samples'])
    O=[];tm=time.monotonic()
    for Z in R:
        s=Z[:4];t=Z[4];V=[evaluate(W,s,t,k) for k,W in enumerate((A,B,C))]
        assert tensor_ok(V[0],V[1],list(zip(*V[2],strict=True)))==[0,0,0]
        counts,L=pack(V)
        item=dict(params=list(map(str,Z)),nested_modular_survivors=counts,exact_packets=L);O.append(item);print(item,time.monotonic()-tm,flush=True)
        Path('DPS48-FOUR-PRODUCT-PACKET-SCOUT.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
