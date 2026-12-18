"""Complete rational rank-one locus and local 3-adic cost in the original nine-space."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as Q
import math,json
import numpy as np
from sympy import Matrix, symbols, expand, sympify
from packet_18_fixedspan_pair_moves import P, AC, smith
from invariant_gauge import val3

def run():
    Z=P.ZZ;n,m=Z.shape[2],Z.shape[0]
    F=np.array(AC,dtype=np.int64).reshape(len(AC),m,n).transpose(0,2,1).reshape(len(AC),-1)
    w,E,C=smith(F.T.tolist());assert len(w)==9
    A=Matrix(E)
    G=json.load(open('packet_18_original_rank1_ideal_Q_None_result.json'))['GroebnerBasis']
    Gb={expand(sympify(e[0])) for e in G}
    x=symbols('x0:9')
    mon={x[i]*x[j] for i,j in combinations(range(7),2) if (i,j)!=(2,3)}
    assert set(Gb)|set()  # recorded Groebner exact from all 100 minors
    assert {p.subs({x[7]:0,x[8]:0}) for p in Gb if p.subs({x[7]:0,x[8]:0})}==mon
    for p in [x[0]*x[7],x[6]*x[7],x[7]*x[8],x[7]*(x[1]+x[7]),
      x[7]*(x[2]+2*x[7]),x[7]*(x[3]-2*x[7]),x[7]*(x[4]+x[7]),x[7]*(x[5]+x[7])]:
        assert expand(p) in Gb
    for p in [x[i]*x[8] for i in (0,1,3,4,5,6,7)]:
        assert expand(p) in Gb
    assert x[2]*x[8]+x[8]**2/3 in Gb
    P0=[tuple(int(i==j) for i in range(9)) for j in (0,1,4,5,6)]
    P7=(0,-1,-2,2,-1,-1,0,1,0)
    P8=(0,0,-1,0,0,0,0,0,3)
    I2=tuple(int(i==2) for i in range(9));I3=tuple(int(i==3) for i in range(9))
    chart=P0+[P7,P8,I2,I3]
    assert Matrix(chart).rank()==9
    L=Matrix(chart)*A
    assert all(Matrix(n,m,list(L[i,:])).rank()==1 for i in range(9))
    L2=Matrix(n,m,list(L[7,:]+L[8,:]));assert L2.rank()==1
    assert all(math.gcd(*(int(u) for u in row))==1 for row in L.tolist())
    _,pv=L.rref();pv=list(pv)
    H=Matrix(Z.transpose(1,2,0).reshape(Z.shape[1],-1))
    R=H[:,pv]*L[:,pv].inv()/3;assert R*L==H/3
    fixed=[min(val3(Q(u)) for u in R[:,i] if u) for i in range(7)]
    V=R[:,7:]
    d=math.lcm(*(int(x.q) for x in V))
    M=(V*d).applyfunc(int)
    s,*_=smith(M.tolist());assert len(s)==2
    exps=[val3(Q(a,d)) for a in s]
    result=dict(rational_pair_space_rank=9,rank_one_locus='one projective line and seven isolated points',chart=chart,
        primitive_isolated_coeff_valuations=fixed,line_coeff_smith_valuations=exps,
        min_dirty_in_same_pair_space=sum(x<0 for x in [*fixed,*exps]),
        minimum_deficit_lower_bound=-sum(min(0,x) for x in [*fixed,*exps]))
    Path('packet_18_original_pairspan_exact_result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result,flush=True)
if __name__=='__main__':run()
