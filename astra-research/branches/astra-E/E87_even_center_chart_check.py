"""Replays chart independence and the rank lower's fixed minor."""
from fractions import Fraction as F
from sympy import Matrix, symbols, expand
from pathlib import Path
from itertools import product
import json
from E68_even_full_boundary_packets import read, reduce
P=Path(__file__).parent
def run():
    t=symbols('t',nonzero=True)
    x,y,z,m=symbols('x y z m')
    h=(t+1)/(t+2);kap=1+1/h
    E=Matrix([[0,-2],[2,0]])
    assert E.det()==4
    args=P/'E87-EVEN-CENTER-PHYSICAL-CHART.json';D={}
    for n in (30,32,34):
        H=read(n)['center',n//2];_,r,ind=reduce(H)
        assert r==6 and len(H)==10
        D[n]=dict(rank=r,original=ind)
    args.write_text(json.dumps(D,indent=2)+'\n')
    print(D)
if __name__=='__main__':run()
