"""Exact finite replays of the two-versus-three binary precision boundary."""
from collections import Counter
import itertools,math,json,sys
from pathlib import Path
from fractions import Fraction as Q
from check import two,logfloor,round_normal
P=Path(__file__).resolve().parent
def caps(p,h=None):
    return [M for M in range(2**p+1,2**(p+1),2)if h is None or ((M%4==3)==h)]
def poly(p,h):
    return {M:Q(2,M)for M in caps(p,h)}
def mult(A,B):
    C=Counter()
    for a,x in A.items():
        for b,y in B.items():C[a*b]+=x*y
    return C
def get_three():
    X=[(poly(p,True),poly(p,False))for p in (2,3,4)]
    W=[]
    for j,k in ((1,2),(2,0),(0,1)):
        z=mult(X[j][0],X[k][1]);z.subtract(mult(X[k][0],X[j][1]))
        W.append({g:a for g,a in z.items()if a})
    L=math.lcm(*(g for z in W for g in z))
    C=[]
    for p,D in zip((2,3,4),W):
        for g,a in sorted(D.items()):
            w=a*g/4;assert w.denominator==1
            if w:C.append((p,Q(L,g),int(w)))
    def atoms(data,h):
        Y=Counter()
        for p,c,w in data:
            # All scales c are positive odd integers. A group element is
            # represented by its odd positive rational after discarding 2 powers.
            for M in caps(p,h):Y[Q(M,c)]+=w*c*Q(2,M)
        return Y
    assert not any(atoms(C,True).values()) and not any(atoms(C,False).values())
    return C
def get_two():
    return [(2,Q(101,M),1)for M in caps(3)]+[(3,Q(101,M),-1)for M in caps(2)]
def evaluate(C):
    cuts=set()
    for p,c,w in C:
        for M in caps(p):
            x=Q(M)/c;e=logfloor(x);x/=two(e);assert 1<=x<2;cuts.add(x)
    edges=sorted(cuts|{Q(1),Q(2)})
    def out(t):return sum(w*round_normal(c*t,p,-100,100)for p,c,w in C)
    for a,b in itertools.pairwise(edges):assert out((a+b)/2)==0
    assert out(Q(1))==out(Q(2))==0
    b=[(s,out(s))for s in edges if out(s)]
    return dict(terms=[[p,[c.numerator,c.denominator],w]for p,c,w in C],
                exact_unrounded_slope=[sum(w*c for p,c,w in C).numerator,sum(w*c for p,c,w in C).denominator],
                continuity_intervals=len(edges)-1,
                nonzero_ties=[[[x.numerator,x.denominator],[v.numerator,v.denominator]]for x,v in b])
if __name__=='__main__':
    A=evaluate(get_three());B=evaluate(get_two())
    assert A['exact_unrounded_slope'][0] and B['exact_unrounded_slope'][0]
    assert not A['nonzero_ties'] and B['nonzero_ties'] and all(x[0][1]%101==0 for x in B['nonzero_ties'])
    z={'three_binary_precisions':A,'two_binary_precisions_dyadic_only':B}
    f=P/'mixed.json'
    if '--verify' in sys.argv:assert json.loads(f.read_text())==z
    else:f.write_text(json.dumps(z,indent=2)+'\n')
    print([(k,len(v['terms']), v['continuity_intervals'],v['exact_unrounded_slope'],len(v['nonzero_ties']))for k,v in z.items()])
