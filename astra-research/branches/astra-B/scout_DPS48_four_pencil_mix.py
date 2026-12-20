"""Numerical exact-modular feasibility of mixing both fixed-leg two-dimensional charts."""
from fractions import Fraction as F
from pathlib import Path
from flint import fmpq
import json,time
from scout_DPS48_transported_pair_mixing import rank
from audit_DPS48_surface_pair_minors import ctx
from scout_DPS48_F37_curve_arithmetic import ref
from slp_tools import tensor_ok
def mp(L):return ctx.from_dict({(i,j):fmpq(w)for i,j,w in L})
def ff(x):return F(int(x.numerator),int(x.denominator))
def M(U,s,t):
    g=mp(U['moving_denominator'])(s,t)
    return [[ff(mp(a)(s,t)/g)for a in R]for R in U['moving_numerator']]
def Q(U,s,t):return [[ff(mp(a)(s,t))for a in R]for R in U['C']]
def main():
    H=json.loads(Path('DPS48-FIXED-LEG-TWO-PARAM-EXACT.json').read_bytes());J=[]
    for S in [(F(2,7),F(1,3),F(-1,4),F(-1,3)),(F(1,4),F(-1,4),F(2,7),F(3,5)),(F(3,7),F(1,3),F(2,7),F(-1,3))]:
        a,b,c,d=[fmpq(x.numerator,x.denominator)for x in S];A=M(H[1],a,b);B=M(H[0],c,d);C0=Q(H[1],a,b);C1=Q(H[0],c,d)
        assert tensor_ok(A,ref[1],list(zip(*C0,strict=True)))==[0,0,0]
        assert tensor_ok(ref[0],B,list(zip(*C1,strict=True)))==[0,0,0]
        R=dict(params=list(map(str,S)),rank=rank(A,B));J.append(R);print(R,flush=True)
    Path('DPS48-FOUR-PENCIL-MIX-SCOUT.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':main()
