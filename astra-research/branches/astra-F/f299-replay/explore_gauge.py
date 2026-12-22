from fractions import Fraction as F
from collections import defaultdict
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'f295-replay'))
from check_strassen_valuation import U,V,C,base,vv
class P(dict):
    def __init__(self,x=0):
        super().__init__(x if isinstance(x,dict) else {(0,0):F(x)} if x else {})
    def __add__(a,b):
        b=P(b);c=defaultdict(F,a)
        for k,v in b.items(): c[k]+=v
        return P({k:v for k,v in c.items() if v})
    __radd__=__add__
    def __neg__(a):return P({k:-v for k,v in a.items()})
    def __sub__(a,b):return a+-P(b)
    def __mul__(a,b):
        c=defaultdict(F)
        for (i,j),v in a.items():
            for (s,t),w in P(b).items():c[i+s,j+t]+=v*w
        return P({k:v for k,v in c.items() if v})
    __rmul__=__mul__
    def eval(a,y,z):
        return sum((c*y**i*z**j for (i,j),c in a.items()),F(0))
    def __repr__(a):
        return ' + '.join(f'{v}Y^{i}Z^{j}' for (i,j),v in sorted(a.items())) or '0'
def mm(x,y):return [[sum(a*b for a,b in zip(u,v)) for v in zip(*y)] for u in x]
def flat(x):return x[0]+x[1]
def main():
 G=[[[1,F(1,2)],[0,P({k:1})]] for k in ((1,0),(0,1),(1,0))]
 H=[[[1,P({k:F(-1,2)})],[0,P({k:1})]] for k in ((-1,0),(0,-1),(-1,0))]
 y,z=F(127,121),F(61,68)
 for tv in zip(U,V,C):
    u,v,w=[flat(mm(mm(G[j],[tv[j][:2],tv[j][2:]]),H[(j+1)%3])) for j in range(3)]
    p=sum(x*x for x in u)*sum(x*x for x in v)
    L=sum(w0 if P(w0).eval(y,z)>=0 else -w0 for w0 in w)
    print(P(p), '|',P(L), '|',w)
if __name__=='__main__':main()
