from fractions import Fraction as F
from collections import defaultdict, Counter
from pathlib import Path
from itertools import product
import sys,json
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'f295-replay'))
from check_strassen_valuation import U,V,C,base,vv

class P(dict):
    def __init__(self,x=0):
        super().__init__(x if isinstance(x,dict) else {(0,0):F(x)} if x else {})
    def __add__(a,b):
        b=P(b);c=defaultdict(F,a)
        for k,v in b.items():c[k]+=v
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

def X(i,j,c=1):return P({(i,j):F(c)})
def mm(x,y):return [[sum(a*b for a,b in zip(u,v)) for v in zip(*y)] for u in x]
def flat(x):return x[0]+x[1]

def main():
    G=[[[1,F(1,2)],[0,X(*k)]] for k in ((1,0),(0,1),(1,0))]
    H=[[[1,X(*k,F(-1,2))],[0,X(*k)]] for k in ((-1,0),(0,-1),(-1,0))]
    n=X(-1,0,F(1,2));p=X(-1,0,F(1,4));y=X(1,0)
    vals=[(1,0,0,1),(0,n,0,-1),(F(1,2),p,y,F(1,2)),
            (1,n,0,0),(-F(1,2),p,y,-F(1,2)),(0,n,0,1),(1,-n,0,0)]
    c0=X(-1,1)+X(1,-1)
    c1=X(1,0)+X(-1,0,F(1,4));t2=1+X(0,-2,F(1,4))
    c2=X(-1,1)+X(-1,-1,F(1,4))
    expected=[c0*c0,c1*c1*t2,c2*c2,c1*c1*t2,c2*c2,c1*c1*t2,c1*c1*t2]
    all_uvw=[]
    for j,tv in enumerate(zip(U,V,C)):
        u,v,w=[flat(mm(mm(G[i], [tv[i][:2],tv[i][2:]]),H[(i+1)%3]))
               for i in range(3)]
        q=sum(x*x for x in u)*sum(x*x for x in v)
        assert P(q)==expected[j]
        assert list(map(P,w))==list(map(P,vals[j]))
        all_uvw.append((u,v,w))
    sample=0
    for yi,yd,zi,zd in product((1,3,7,9),(1,5,11),(1,3,9),(1,7,13)):
        y,z=F(yi,yd),F(zi,4*zd)
        assert vv(y)==0 and vv(z)==-2
        B=base(y,z)
        rows=[]
        for j,(u,v,w) in enumerate(B):
            assert [list(map(lambda x:P(x).eval(y,z),r)) for r in all_uvw[j]]==[u,v,w]
            q=sum(x*x for x in u)*sum(x*x for x in v)
            val_q=F(vv(q),2)
            vmin=min(vv(x)+val_q for x in w if x)
            rows.append((q,sum(map(abs,w)),val_q+vv(sum(map(abs,w))),vmin))
        groups=Counter(rows)
        assert sorted(n for n in groups.values())==[1,2,4]
        assert min(row[3] for row in rows)==-4
        totals=sorted(row[2]+vv(F(n)) for row,n in groups.items())
        assert totals==[-3,-1,-1] and min(totals)-2==-5
        sample+=1
    print(json.dumps(dict(status='PASS',symbolic_squared_radical_groups=3,
                          symbolic_weight_columns=7,exact_rational_gauges=sample,
                          raw_atom_min_v2=-4,mean_v2=-5,normalized_min_v2=1,
                          reduced_function_field_radical='sqrt(1+1/(4z^2))'),indent=2))
if __name__=='__main__':main()
