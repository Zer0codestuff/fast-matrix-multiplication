"""Finite exact arithmetic checks for the Hall-ratio geometric-family proof.

Verifies constants, probability inequalities and conditional product laws
on literal finite abstract outcome tuples. Generates no random graphs, calls
no optimizer and measures no implementation performance. The asymptotic proof
is in README.md; these are finite guards only.
"""

from fractions import Fraction as F
from itertools import product
from math import comb
from collections import defaultdict, Counter
import json

R=2**64
Q=2**24
C=Counter()

def check(label, ok):
    assert ok, label
    C[label]+=1

check("global_constants", 96*30**5 < 2**32)
check("global_constants", 6*30**5 < 2**28)
check("global_constants", F(128,2**20-1) < F(1,4))
summ=F(0)
logs=F(0)
for k in range(1,257):
    c=100*(k+1)**4
    check("degree_guards", k+1<=2**k)
    check("degree_guards", c<=2**(7+4*k))
    check("degree_guards", 4*c<=2**(9+4*k))
    check("degree_guards", F(9+4*k,64)<=2**k)
    check("degree_guards", 2*c <= R**k)
    summ+=F(c,Q**k)
    logs+=F(c*(9+4*k),64)
    check("nested_cost_guards", summ <= F(128,2**20-1))
    check("nested_cost_guards", logs <= 256*2**(5*k))
    check("nested_cost_guards", 256*2**(5*k)<=Q**(k+1)//4)
    check("hall_exponential_base", 96*30**5*k**20 <= R**k)
    check("hall_exponential_base", 6*30**5*k**25 <= R**k)
    check("fractional_exp_guard", 2*(1+2*k)<=50*(k+1)**2)
    check("fractional_exp_guard", F(100*(k+1)**4,(k+1)**2)==100*(k+1)**2)

prev=None
for k in range(1,65):
    sizes=[R**(k+i) for i in range(k)]
    n=sum(sizes)
    check("all_orders", n==R**k*(R**k-1)//(R-1))
    check("all_orders", n<2*sizes[-1])
    if prev is not None: check("all_orders", n<=2*R**2*prev)
    prev=n
    for i in range(k):
        visited=[i];d=1;numgroups=1
        while i+d<k:
            js=list(range(i+d,min(i+2*d,k)))
            visited+=js;numgroups+=1
            A=sizes[i+d];M=sum(sizes[j] for j in js)
            check("physical_dyadic_bank", M<=2*A*R**d)
            check("physical_dyadic_bank", 2*sizes[i]*R**d==2*A)
            for x in {1, min(k,2*sizes[i]), 2*sizes[i]}:
                base=F(6*30**5*d**20*R**d*x**4,A**4)
                check("actual_induced_size_base", base<=F(1,R**(2*d)))
                if x<=k:
                    check("small_size_base", F(6*30**5*k**25,R**(3*k))<=F(1,R**(2*k)))
            for u in js:
                for v in range(u+1,js[-1]+1):
                    check("edge_intensity_guard", F(100*(v-u+1)**4,sizes[u])<=F(100*d**4,A))
            d*=2
        check("dyadic_partition", visited==list(range(i,k)))
        check("dyadic_partition", numgroups<=1+(k-1).bit_length())
        if i:
            check("discarded_prefix_guard", sum(sizes[:i])<=F(4,3)*sizes[i-1])
        for ell in range(1,k-i):
            mi=(sizes[i]+(ell+1)**2-1)//(ell+1)**2
            mj=(sizes[i+ell]+(ell+1)**2-1)//(ell+1)**2
            check("density_ceiling", F(mi,sizes[i])>=F(1,(ell+1)**2))
            check("density_ceiling", F(mj,sizes[i+ell])>=F(1,(ell+1)**2))
            check("density_ceiling", 1<=mi<=mj<=sizes[i+ell])
            check("density_ceiling", F(100*(ell+1)**4*mi,sizes[i])>=100*(ell+1)**2)
            check("edge_intensity_guard", F(100*(ell+1)**4,sizes[i])<=1)

for k in range(1,7):
    for den in range(1,7):
        grid=range(den+1)
        for a in product(grid,repeat=k):
            valid=all(min(a[i],a[j])*(j-i+1)**2<den for i in range(k) for j in range(i+1,k))
            if valid: check("summable_profile", sum(a)<=3*den)

for s in range(2,27):
    for h in range(1,s//2+1):
        block=s//h
        for den in range(1,14):
            for numer in range(den+1):
                p=F(numer,den)
                lower=F(1,2)*min(F(1),F(s,h*2)*p)
                grouped=(1-(1-p)**block)**h
                actual=F(sum(comb(s,k)*numer**k*(den-numer)**(s-k)
                             for k in range(h,s+1)),den**s)
                check("exact_binomial_block_tail", grouped>=lower**h)
                check("exact_binomial_block_tail", actual>=grouped)
for s in range(1,41):
    for d in range(s+1):
        for m in range(s+1):
            actual=F(comb(s-m,d),comb(s,d)) if d<=s-m else F(0)
            check("exact_hypergeometric_avoidance", actual<=F(s-m,s)**d)

# Exact conditional product law in a small purely mathematical product space.
for u,U,v,V in [(1,3,1,2),(2,3,1,4),(1,2,2,3),(3,4,3,5)]:
    rows=[]
    for a in product((0,1),repeat=5):
        h=sum(a[:2]);j=sum(a[2:])
        w=u**h*(U-u)**(2-h)*v**j*(V-v)**(3-j)
        ok=h>=1 and j>=2
        rows.append((a,w,ok))
    good={a:w for a,w,ok in rows if ok}
    g=sum(good.values());Z=U**2*V**3;b=Z-g
    check("row_normalization", sum(w for _,w,_ in rows)==Z)
    left=defaultdict(int);right=defaultdict(int);joint=defaultdict(int)
    for a,w in good.items():
        left[a[:2]]+=w;right[a[2:]]+=w;joint[a[:2],a[2:]]+=w
    for (x,y),w in joint.items():
        check("conditional_block_product", w*g==left[x]*right[y])
    obs=defaultdict(int);ind=defaultdict(int)
    for (a,wa,ia),(bstate,wb,ib),(c,wc,ic) in product(rows,repeat=3):
        states=(a,bstate,c);indicator=(ia,ib,ic)
        mass=wa*wb*wc
        ind[indicator]+=mass
        if sum(indicator)>=2:
            pair=tuple(states[i] for i,t in enumerate(indicator) if t)[:2]
            obs[indicator,pair]+=mass
        C["literal_three_row_outcomes"]+=1
    for indicator,mass in ind.items():
        ok=sum(indicator)
        check("admissibility_indicator_mass", mass==g**ok*b**(3-ok))
        if ok>=2:
            for a,x in good.items():
                for c,y in good.items():
                    check("accepted_row_product", obs[indicator,(a,c)]==x*y*g**(ok-2)*b**(3-ok))
    for block,th in ((left,1),(right,2)):
        bycnt=defaultdict(set)
        for a,w in block.items():
            bycnt[sum(a)].add(w)
        check("uniform_given_degree", all(len(ws)==1 for ws in bycnt.values()))

print(json.dumps({"scope":"finite exact arithmetic guards; no graph generation, no implementation benchmark",
                  "counts":dict(sorted(C.items())),"total":sum(C.values())},sort_keys=True,indent=2))
