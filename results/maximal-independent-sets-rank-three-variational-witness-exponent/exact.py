"""Finite exact arithmetic controls for the accompanying extremal-count proof."""
from fractions import Fraction as F
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from math import factorial
import json

M = 64
Q = 2 ** 64
r = F(2000, 5883)
d = 1/r
C = F(159313, 100000)

def outward(lo, hi, scale=Q):
    assert lo <= hi
    return (F((lo*scale)//1, scale), F(-((-hi*scale)//1), scale))

def product(x, y):
    assert x[0] > 0 and y[0] > 0
    return outward(x[0]*y[0], x[1]*y[1])

def scale(x, a):
    assert a > 0
    return outward(x[0]*a, x[1]*a)

def add(x,y):
    return outward(x[0]+y[0], x[1]+y[1])

def negative(x):
    return (-x[1],-x[0])

def bracket_root(a):
    p,q = a.numerator,a.denominator
    assert a > 0
    cap = Q**q
    def below(j):
        return (j**q)<<p <= cap
    lo, hi = 0, Q
    while hi-lo>1:
        j=(lo+hi)//2
        if below(j): lo=j
        else: hi=j
    assert below(lo) and not below(hi)
    return F(lo,Q),F(hi,Q)

def beta_half_sum(a,b):
    # sum (a)_k/k! * 2^-k/(b+k)
    g,total = F(1),F(0)
    for k in range(M):
        assert 0<g<=1
        total += g/F(2**k)/(b+k)
        g *= (a+k)/(k+1)
    return outward(total,total+F(2,2**M*M))

def log_one(x):
    assert x>0
    u=(x-1)/(x+1)
    z=u
    total=F(0)
    for j in range(M):
        total += 2*z/(2*j+1)
        z *= u*u
    err=2*abs(z)/((2*M+1)*(1-u*u))
    return outward(total-err,total+err)

def log_interval(x):
    return log_one(x[0])[0],log_one(x[1])[1]

def bracket_decimal(x, k=12):
    # Integer endpoints in units of 10^-k; no floating formatting is used.
    lo,hi=outward(*x,scale=10**k)
    return [int(lo*10**k),int(hi*10**k)]

def certificate():
    B0=add(product(bracket_root(r),beta_half_sum(F(1,2),r)),
           product(bracket_root(F(1,2)),beta_half_sum(1-r,F(1,2))))
    Id=scale(B0,r)
    alpha=scale(product(Id,Id),d/2)
    Zv=2/(d+2)
    z=F(1,1)/(2*r+2)
    tot=F(0)
    for k in range(M):
        tot+=z
        z*=F(k+1,2)/(2*r+3+k)
    D=outward(tot,tot+2*z)
    A=add(negative(D),negative(log_one(Zv)))
    Bs=add(scale(D,2*r),log_interval(scale(alpha,Zv)))
    lc=log_one(C)
    assert A[1] < lc[0] and Bs[1] < lc[0]
    return {name:bracket_decimal(x) for name,x in [
        ("beta",B0),("I_d",Id),("alpha",alpha),("D",D),
        ("A",A),("B_star",Bs),("log_c",lc),
        ("strict_margin_A",add(lc,negative(A))),
        ("strict_margin_B",add(lc,negative(Bs)))]}

def region_probability(S,W):
    """Literal product integration over the finitely many ordered cells."""
    total=F(0)
    for order in permutations(S):
        p={v:i for i,v in enumerate(order)}
        powers=[0]*len(S)
        for witness in W:
            if witness:
                powers[min(p[v] for v in witness)]+=1
        acc,den=0,1
        for j,k in enumerate(powers,1):
            acc+=k
            den*=j+acc
        total+=F(1,den)
    return total

def fixed_core(s,edges):
    n=s+len(edges)
    requirements=[0]*s+[sum(1<<u for u in e) for e in edges]
    # Count linear extensions independently of the integration formula.
    # Only the two hard-coded finite posets below are used.
    end=(1<<n)-1
    @lru_cache(None)
    def count(mask):
        if mask==end: return 1
        return sum(count(mask|(1<<i)) for i,pre in enumerate(requirements)
                   if not (mask>>i)&1 and (pre&mask)==pre)
    n_ext=count(0)
    prob=region_probability(tuple(range(s)),edges)
    assert prob==F(n_ext,factorial(n))
    return prob,{"vertices":n,"extensions":n_ext,"factorial":factorial(n),
                 "probability":[prob.numerator,prob.denominator],
                 "finite_precedence_states":count.cache_info().currsize}

def literal_small(n,arities):
    # Exhaustive finite truth tables, not a general enumeration claim.
    E=[sum(1<<u for u in e) for a in arities for e in combinations(range(n),a)]
    orders=list(permutations(range(n)))
    positions=[]
    for order in orders:
        p=[0]*n
        for j,i in enumerate(order):p[i]=j
        positions.append(tuple(p))
    N=factorial(n)
    tested=Counter()
    for em in range(1<<len(E)):
        edges=[e for j,e in enumerate(E) if em>>j&1]
        ok=[all((mask&e)!=e for e in edges) for mask in range(1<<n)]
        maximal=[mask for mask in range(1<<n) if ok[mask] and
                 all(not ok[mask|(1<<v)] for v in range(n) if not mask>>v&1)]
        assert F(len(maximal))<=C**n
        tested["hypergraphs"]+=1
        tested["max_count_seen"]=max(tested["max_count_seen"],len(maximal))
        freq=Counter()
        for order in orders:
            mask=0
            for v in order:
                nxt=mask|(1<<v)
                if ok[nxt]:mask=nxt
            assert mask in maximal
            freq[mask]+=1
            tested["actual_priority_outputs"]+=1
        assert set(freq)==set(maximal)
        for mask in maximal:
            S=tuple(v for v in range(n) if mask>>v&1)
            outside=tuple(v for v in range(n) if not mask>>v&1)
            deps=[]
            for w in outside:
                e=next(e for e in edges if e>>w&1 and e&(mask|(1<<w))==e)
                witness=tuple(v for v in S if e>>v&1)
                assert len(witness)<=2
                deps.append(witness)
                tested["witness_size_"+str(len(witness))]+=1
            pcount=0
            for order,p in zip(orders,positions):
                event=all(all(p[v]<p[w] for v in dep) for w,dep in zip(outside,deps))
                if event:
                    state=0
                    for v in order:
                        nxt=state|(1<<v)
                        if ok[nxt]:state=nxt
                    assert state==mask
                    pcount+=1
                    tested["literal_event_implies_output"]+=1
                tested["witness_priority_predicates"]+=1
            P=region_probability(S,deps)
            assert P==F(pcount,N)
            assert F(freq[mask],N)>=P>=C**(-n)
            tested["exact_witness_integrals"]+=1
            tested["ordered_integration_cells"]+=factorial(len(S))
    return dict(tested)

def kernel_controls():
    count=0
    for ep in (F(0),F(1,17),F(1)):
        for a,b in combinations(range(17),2):
            for c,e in combinations(range(17),2):
                k=lambda i,j: F(min(i,j),16)+ep
                assert k(a,c)*k(b,e)>=k(a,e)*k(b,c)
                count+=1
    return count

def main():
    cert=certificate()
    p4,w4=fixed_core(4,list(combinations(range(4),2)))
    p6,w6=fixed_core(6,[(i,j) for i in range(3) for j in range(3,6)])
    assert p4==F(1,105)<F(1,100)
    assert p6*F(1593,1000)**15<1
    assert p6*C**15>1
    tested={}
    for n in range(6):
        tested["uniform3_n"+str(n)]=literal_small(n,(3,))
    for n in range(5):
        tested["rank3_n"+str(n)]=literal_small(n,(1,2,3))
    ans={"exact_scalar_intervals_units_1e-12":cert,"fixed_K4":w4,
         "fixed_K33":w6,"strict_K33_barrier":True,
         "kernel_rectangles":kernel_controls(),"finite_controls":tested}
    print(json.dumps(ans,indent=2,sort_keys=True))

if __name__=="__main__":
    main()
