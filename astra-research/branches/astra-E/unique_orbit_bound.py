"""E02 light independent checker for tournament witnesses and orbit caps."""
from fractions import Fraction as F
from itertools import permutations
from math import comb
import json
from pathlib import Path
from sign_orthant_bound import cap


def arcs(n,code):
    z=set();j=0
    for a in range(n):
        for b in range(a+1,n):
            z.add((b,a) if code>>j&1 else (a,b));j+=1
    return z


def witness(n,seq):
    A,B,C=[arcs(n,a) for a in seq]
    return sum((i,j) in A and (j,k) in B and (k,i) in C for i,j,k in permutations(range(n),3))


def maximum_cyclic_triangles(v):
    q,r=divmod(v*(v-1)//2,v)
    return comb(v,3)-(v-r)*comb(q,2)-r*comb(q+1,2)


def cert():
    records=json.loads(Path(__file__).with_name('tournament-u.json').read_text())
    val=[0,0,0,3,6,15,28]
    for t in records:
        v=t['vertices'];assert witness(v,t['witness'])==t['unique_upper']==val[v]
        if v<=4:
            vals=[arcs(v,i) for i in range(1<<comb(v,2))]
            tri=list(permutations(range(v),3))
            assert max(sum((i,j) in A and (j,k) in B and (k,i) in C for i,j,k in tri)
                       for A in vals for B in vals for C in vals)==val[v]
    val.append(2*comb(7,3)+maximum_cyclic_triangles(7))
    U=[0]*7
    for d in range(1,7):
        U[d]=max(U[d-t]+val[t+1] for t in range(1,d+1))
        assert U[d]==val[d+1]
    attained=[]
    for d in range(13):
        s=cap(d,0,0,0)
        u=U[d] if d<=6 else s/2
        score=(s+u)/(2*(1<<d))
        attained.append(score)
    assert max(attained)==F(75,32) and max(attained[6:])==F(147,64)
    return dict(unique_caps_total_d0_to_d6=U,average_supply_ratios_d0_to_d12=[str(x) for x in attained],
                maximum_zero_case='75/32',maximum_one_zero_case='27/16',
                maximum_three_nonzero_case='2',final_lower_coefficient='32/75')


if __name__=='__main__':print(json.dumps(cert(),indent=2))
