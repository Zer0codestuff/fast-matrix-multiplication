from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import sqrt
from random import Random

def verify(q,r):
    n=2*q*q
    g={(a*q+b,q*q+x*q+(a*x+b)%q) for a in range(q) for b in range(q) for x in range(q)}
    available=[p for p in combinations(range(n),2) if p not in g]
    l=r.randrange(q*q+1)
    s=r.randrange(q*q-l+1)
    loops=set(r.sample(range(n), l))
    f=set(r.sample(available,s)); H=g|f
    t=Counter()
    for tr in combinations(range(n),3):
        ed=set(combinations(tr,2))
        if ed<=H:t[len(ed&f)]+=1
    assert t[0]==0 and t[1]<=s
    d=Counter(v for ij in f for v in ij)
    assert t[2]<=sum(x**1.5 for x in d.values())/(2*sqrt(2))+2*s+1e-8
    assert sum(x**1.5 for x in d.values())<=s*sqrt(2*(s+1))+1e-8
    assert t[3]<=sqrt(2)*s**1.5/3+1e-8
    count=len(loops)+sum(sum(i in loops for i in ij) for ij in H)+sum(t.values())
    allowed=H|{(i,i) for i in loops}
    brute=sum(set(combinations(tr,2))<=allowed for tr in combinations_with_replacement(range(n),3))
    assert count==brute
    assert count<=(q+1)*l+5*s+0.5*s*sqrt(s+1)+sqrt(2)*s**1.5/3+1e-8
    return count

if __name__=='__main__':
    r=Random(971)
    for q in (2,3,5,7):
        a=[verify(q,r) for _ in range(32)]
        print(q,'32 masks checked, survivors',sum(a))
    for q in range(141,10000):
        assert 5+sqrt(q*q+1)/2+sqrt(2)*q/3<q+1
    print('cubic cutoff verified at 141 and all consecutive integers through 9999')
