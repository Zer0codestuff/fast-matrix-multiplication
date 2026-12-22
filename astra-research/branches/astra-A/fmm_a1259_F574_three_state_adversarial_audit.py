"""Independent exact finite F574 counterexample search: 3 states, rational constraints."""
from itertools import combinations,product
from collections import Counter
import json, random
from pathlib import Path
N=3
def det(A):
    if not A:return 1
    return sum((-1)**i*a*det([r[:i]+r[i+1:] for r in A[1:]])for i,a in enumerate(A[0])if a)
def feasible(P):
    K=[(tuple(int(i==j)for j in range(N)),1)for i in range(N)]
    K+=[(tuple(v-2*(i==j)for j,v in enumerate(r)),2)for i,a in enumerate(P)for r in a]
    # w_j>=1 makes the rational feasible polyhedron pointed; if nonempty, it has a vertex.
    for L in combinations(K,N):
        A,b=zip(*L);d=det(A)
        if not d:continue
        X=[det([r[:j]+(v,)+r[j+1:]for r,v in L])for j in range(N)]
        if d<0:X=[-x for x in X];d=-d
        if all(sum(a*x for a,x in zip(C,X))>=h*d for C,h in K):return (X,d)
    return None
def small_rho(B,M):
    A=[tuple(2*(i==j)-x for j,x in enumerate(r))for i,r in enumerate(M)]
    # Coefficients of det(t I + 2I - 2Mreal) are sums of principal minors.
    # They are all nonnegative iff Perron root of Mreal <= 1:
    # conjugate pairs with Re(lambda)<=1 contribute nonnegative coefficients,
    # and otherwise a positive real root precludes their all being nonnegative.
    return all(sum(det([tuple(A[i][j]for j in C)for i in C])for C in combinations(range(len(M)),k))>=0
               for k in range(1,len(M)+1))
def weak(P):
    for k in range(1,N+1):
        for B in combinations(range(N),k):
            L=[[r for r in P[i]if not any(v for j,v in enumerate(r)if j not in B)]for i in B]
            for M in product(*L):
                Q=[tuple(r[j]for j in B)for r in M]
                if small_rho(B,Q):return B,M
    return None
def main():
    rng=random.Random(5741259);H=Counter()
    for i in range(1250):
        P=[[tuple(rng.choice((0,0,0,1,2,3,4))for _ in range(N))for _ in range(rng.randint(1,3))]for _ in range(N)]
        x,y=feasible(P),weak(P)
        assert bool(x)!=bool(y),(P,x,y)
        H['strict_positive' if x else 'closed_'+str(len(y[0]))]+=1
    P=[[(0,4,0)],[(4,0,0)],[(2,0,2)]]
    x,y=feasible(P),weak(P)
    assert x and not y
    # In a (two-phase) equal-value upper/lower toy, a truncated action [0,2] at
    # phase 0 looks subcritical on {0}; the selected action is not closed there.
    # Pure external floor: multiplicative-only cost <= 1+sum H_t equals log2 5
    # for R_m=R_{m-1}+5^m, but its single internal transition weighs 1/5.
    r=1
    for m in range(1,51):r+=5**m
    assert 5**50<r<2*5**50
    # Ordinary primal support of one closed component, with another phase above a trap.
    Q=[[(2,0,0)],[(0,0,4)],[(0,4,0)]]
    x,y=feasible(Q),weak(Q)
    assert not x and y[0]==(0,)
    out=dict(random_cases=1250,counts=dict(H),truncated_false_zero=[P,0],external_floor_payment=r,
             proper_critical_block=[Q,y])
    with Path('FMM-A1259-F574-three-state-adversarial-audit.json').open('x')as file:json.dump(out,file,indent=2);file.write('\n')
    print(out)
if __name__=='__main__':main()
