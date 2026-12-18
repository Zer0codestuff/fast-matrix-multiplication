"""Four-term, topology-independent lower bound on scalings in fixed rank-48 scheme."""
from fractions import Fraction as F
import math,itertools,json
from pathlib import Path
from slp_tools import parse,calc,tensor_ok

PAIRS=((3,16),(8,27))

def primitive(row):
 den=math.lcm(*(x.denominator for x in row));z=[int(x*den) for x in row];c=math.gcd(*z);assert c>0
 return tuple(x//c for x in z),F(c,den)

def torsion(u,v):
 group={tuple((a*x+b*y)%4 for x,y in zip(u,v)) for a,b in itertools.product(range(4),repeat=2)}
 return group,{x for x in group if all(z%2==0 for z in x)}

def main():
 A,B,C=[calc(parse(q,16,48))[1] for q in ('sources/201_L.slp','sources/201_R.slp','201-Pt.slp')]
 # Also verify the supplied three direct/dual matrices represent the expected tensor.
 assert tensor_ok(A,B,list(zip(*C)))==[0,0,0]
 P=[[primitive(x) for x in X] for X in (A,B,C)]
 answer=[]
 for X in P:
    H=[]
    for i,j in PAIRS:
        u,_=X[i];v,_=X[j];a,b=torsion(u,v);assert len(b)==4;H.append((u,v,a,b))
    Z0=(0,)*16;assert H[0][3]&H[1][3]=={Z0}
    data=[]
    for u,v,g,t in H:
        data.append(dict(generators_mod4=[[x%4 for x in u],[x%4 for x in v]],group_size=len(g),order_dividing_two=[list(a) for a in sorted(t)]))
    answer.append(data)
 for i in itertools.chain(*PAIRS):assert math.prod(X[i][1] for X in P)==F(1,4)
 out=dict(zero_based_pairs=PAIRS,weight_each='1/4',phases=answer,scale_lower_bound=4)
 Path('TENSOR-SCALE-FOUR-TERM-CERTIFICATE.json').write_text(json.dumps(out,indent=2)+'\n')
 print('Four-term proof verified:',PAIRS,'need >=4 scalings for the fixed 48-term projective decomposition, regardless of linear topology.')

if __name__=='__main__':main()
