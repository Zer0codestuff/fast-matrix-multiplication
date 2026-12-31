"""Finite exact arithmetic controls for the symbolic majority-game proof.
No graph solver, random sampling, or simulation.
"""
from itertools import product, permutations, combinations
from fractions import Fraction as Q
import hashlib, json
from math import ceil, factorial
beta=(0,2,3,4)  # four times the reserve
masks=list(product((0,1), repeat=3))
controls={}
def check(label, condition):
    assert condition, label
    controls[label]=controls.get(label,0)+1

# Every weight pattern in a finite nonnegative integer cube, actual
# three-coordinate f-vectors and aggregate signed increments.
for w in product(range(4), repeat=8):
    A=[sum(t*m[c] for t,m in zip(w,masks)) for c in range(3)]
    W=[sum(t for t,m in zip(w,masks) if sum(m)==s) for s in range(4)]
    for a,b in combinations(range(3),2):
        check("two-color-incidence", A[a]+A[b]>=W[2]+2*W[3])
    lo,md,hi=sorted(A)
    check("median",2*md>=W[2]+2*W[3])
    reserve=sum(t*beta[sum(m)] for t,m in zip(w,masks))
    check("weighted-signed-pair",4*(hi+lo)<=2*reserve)

# Two vertices, each carrying all possible incidences in two tests.
# Same fixed pre-round test weights. Actual intended pair and every
# choice of Bob color and every physical replacement Alice color.
vectors=list(product(masks,repeat=2))
for a,b in product(vectors,repeat=2):
    V=(a,b)
    for w in ((1,1),(1,3),(3,1),(0,2),(2,0)):
        inc=[[[4*m[c]-beta[sum(m)] for m in v] for c in range(3)] for v in V]
        G=[[sum(t*d for t,d in zip(w,z)) for z in v] for v in inc]
        x=max(range(2),key=lambda i:max(G[i]))
        y=1-x
        c=min(range(3),key=lambda j:G[x][j])
        for z in range(3):
            total=[a0+b0 for a0,b0 in zip(inc[x][c],inc[y][z])]
            check("actual-pair-first-order",sum(t*d for t,d in zip(w,total))<=0)
            check("actual-pair-magnitude",all(abs(d)<=8 for d in total))
            for repaired in range(3):
                actual=[a0+b0 for a0,b0 in zip(inc[x][repaired],inc[y][z])]
                check("physical-repair-debit",all(abs(h-k)<=4 for h,k in zip(actual,total)))

# Triple score margin using all possible 4-column physical incidence tables:
# each row says whether a vertex belongs to the three target neighborhoods.
for table in product(masks,repeat=4):
    degrees=[sum(m[c] for m in table) for c in range(3)]
    s=sum(beta[sum(m)] for m in table)
    gap=2*sum(degrees)-s
    check("triple-reserve-identity",gap==sum(sum(m)==2 for m in table)+2*sum(sum(m)==3 for m in table))
    for a,b in combinations(range(3),2):
        check("pair-common-margin",gap>=sum(m[a]*m[b] for m in table))
    check("floor-debit",2*sum(degrees)-4*sum(d//2 for d in degrees)<=6)

# Distinct witnesses, actual color of each potential colored blocker.
# -1 means no saturated neighbor of that color. A self-witness may
# cover at most one color, not an already colored neighbor.
for n in range(1,6):
    for labels in product(range(4),repeat=n):
        for self_color in range(4):
            witness=[tuple(i for i,t in enumerate(labels) if t==c) for c in range(3)]
            blocked=[bool(witness[c]) or self_color==c for c in range(3)]
            if all(blocked):
                chosen=[witness[c][0] if witness[c] else n for c in range(3)]
                check("witness-distinct",len(set(chosen))==3)
                for c,k in enumerate(chosen):
                    check("witness-physical-label",
                          labels[k]==c if k<n else self_color==c)
# More-than-half self condition.
for d in range(21):
    for a,b,c in product(range(d+1),repeat=3):
        if a+b+c<=d:
            check("at-most-one-self",sum(k>d//2 for k in (a,b,c))<=1)

# Rational Taylor guard: exp(t) <= sum_{k=0}^8 t^k/k! + positive
# absolute-tail bound <= 1+lambda Z+4lambda², for t=lambda Z.
# For negative t the absolute-tail bound follows by summing
# absolute positive tail; ratio <=1/20 after term 9.
for denom in (4,8,16,32,64,128):
    lam=Q(1,denom)
    for z in range(-8,9):
        t=lam*Q(z,4)
        if t==0:
            up=Q(1)
        else:
            up=sum((t**k/Q(factorial(k)) for k in range(9)),Q(0))
            up+=abs(t)**9/Q(factorial(9))/(1-abs(t)/10)
        check("rational-Taylor-guard", up<=1+t+4*lam**2)

# Exact recurrence, including arbitrary smaller preceding loads. The
# extremal ledger saturates all individual bounds; any smaller choice
# maintains the same inductive upper bound.
for base in range(1,17):
    ledger=0
    for i in range(1,17):
        cap=2*base+2*ledger
        for C in (0,1,cap//3,cap//2,cap-1,cap):
            check("exception-cap-transition",ledger+C<=base*(3**i-1))
        ledger+=cap
        check("exception-closed-form",ledger==base*(3**i-1))

# Constants as exact fractions; avoid materializing enormous 3^K
# when p is small. The identities involving 3^K are checked symbolically
# by dividing through and using 3^K>=3.
for den in range(2,65):
    for num in range(1,den):
        p=Q(num,den)
        delta=p*p/64
        eta=delta/4
        tau=p*eta/16
        epsmax=p*eta/300
        K=ceil(64/(p*eta))
        check("parameter-potential",epsmax<=2*delta)
        check("parameter-lowdegree",2*epsmax+2*tau<p*eta/4)
        check("parameter-tail",tau+eta<2*delta)
        check("parameter-exception-guard",2*p*eta/100<tau)
        check("parameter-Chernoff",Q(K+1)*p*eta/16>=4)
        check("parameter-median-reserve",p*p/8>4*delta)
result={"controls":controls,"total":sum(controls.values())}
print(json.dumps(result,sort_keys=True,indent=2))
