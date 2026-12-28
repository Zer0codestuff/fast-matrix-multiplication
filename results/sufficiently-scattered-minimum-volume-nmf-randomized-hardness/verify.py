#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import prod
import json, random
counts=Counter()
def ck(key,expr,n=1):
    assert expr,key
    counts[key]+=n
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def mul(q,x):return tuple(q*a for a in x)
def sign(a):assert a;return 1 if a>0 else -1
def determinant(A):
    A=[list(map(F,row)) for row in A];n=len(A);z=F(1)
    for i in range(n):
        j=next((j for j in range(i,n) if A[j][i]),None)
        if j is None:return F(0)
        if i!=j:A[i],A[j]=A[j],A[i];z=-z
        p=A[i][i];z*=p
        for j in range(i+1,n):
            v=A[j][i]/p
            for k in range(i+1,n): A[j][k]-=v*A[i][k]
    return z

def construct(N,clauses):
    k=3
    while 2**k-1-k<N+1:k+=1
    r=2**k;D=r-1;gauges=[2**i for i in range(k)]
    ng=[j for j in range(1,r) if j not in gauges];mode=ng[0];vs=ng[1:N+1]
    # Clauses use (label, sign of true literal).
    augmented=[[(mode,1),(v,-1)] for v in vs]
    augmented += [[(mode,-1)]+[(vs[i],sg) for i,sg in clause] for clause in clauses]
    augmented += [[(v,-1)] for v in ng[N+1:]]
    def support(j):return (j,)+tuple(g for g in gauges if j&g)
    def inv(j,x):return prod(x[i] for i in support(j))
    cuts=[]
    for j in range(1,r):
        for sg in (-1,1):cuts.append((((j-1,F(sg)),),F(1)))
    for clause in augmented:
        J=sorted(set(i for j,_ in clause for i in support(j)))
        ck('literal_clause_support',3<=len(J)<=k+4)
        for s in product((-1,1),repeat=len(J)):
            vals=dict(zip(J,s));satisfied=any(inv(j,vals)==sg for j,sg in clause)
            if not satisfied: cuts.append((tuple((j-1,F(v)) for j,v in vals.items()),F(len(J)-2)))
    n0=len(cuts);eta=F(1,4*D);c=F(1,2*D);alpha=1-eta;K0=1+c*(D-1)
    def orbit(x):return [tuple(x[j-1]*(-1 if (g&j).bit_count()%2 else 1) for j in range(1,r)) for g in range(r)]
    fallback_s=tuple(1 if j in gauges else -1 for j in range(1,r));fallback=orbit(fallback_s)
    for s in fallback:
        for i in range(D):cuts.append((tuple((j,F(s[j]) if i==j else c*s[j]) for j in range(D)),alpha*K0))
    def satisfied(x,cuts0):return all(sum(v*x[j] for j,v in l)<=b for l,b in cuts0)
    def literal_formula(x):
        vals=dict(zip(range(1,r),x));return all(any(inv(j,vals)==sg for j,sg in clause) for clause in augmented)
    def original_eval(z):return all(any(z[i]==sg for i,sg in clause) for clause in clauses)
    solutions=[z for z in product((-1,1),repeat=N) if original_eval(z)]
    expected=[]
    for z in solutions:
        values={j:-1 for j in ng};values[mode]=1;values.update(zip(vs,z))
        expected+=orbit([1 if j in gauges else values[j] for j in range(1,r)])
    allowed0=set(fallback+expected);allowed=set(expected)
    ck('origin_positive_intercepts',all(b>0 and all(abs(v)<=1 for _,v in l) for l,b in cuts),len(cuts))
    for x in product((-1,1),repeat=D):
        f=literal_formula(x);ck('literal_formula_orbit',f==(x in allowed0));ck('literal_clause_cuts',satisfied(x,cuts[:n0])==f)
        ck('literal_capped_corner',satisfied(x,cuts)==(x in allowed))
    for s in fallback:ck('literal_scaled_fallback_feasible',satisfied(mul(alpha,s),cuts))
    for s in expected:ck('literal_ordinary_feasible',satisfied(s,cuts))
    orbits=[fallback]+[expected[i:i+r] for i in range(0,len(expected),r)]
    for O in orbits:
        ck('literal_orbit_center',all(sum(row[i] for row in O)==0 for i in range(D)),D)
        for i,x in enumerate(O):
            for j,y in enumerate(O):ck('literal_simplex_gram',dot(x,y)==(D if i==j else -1))
        for i,j in product(range(D),repeat=2):ck('literal_column_orthogonality',sum(row[i]*row[j] for row in O)==(r if i==j else 0))
    if len(solutions)>1:return
    a=1 if solutions else alpha;contacts=expected if solutions else fallback
    ck('literal_contact_count',len(contacts)==r)
    # Construct every actual rational input column, all hidden H and W, and verify exact WH.
    W=[tuple(1 for _ in range(r))]+[tuple(-F(s[j],a) for s in contacts) for j in range(D)]
    Wp=[W[0]]+[tuple(v+2 for v in row) for row in W[1:]]
    for l,b in cuts:
        Y=[F(0)]*D
        for i,v in l:Y[i]=v/b
        H=[(1-a*dot(s,Y))/r for s in contacts]
        ck('literal_stochastic_H',sum(H)==1 and min(H)>=0)
        ck('literal_WH',tuple(dot(row,H) for row in W)==(F(1),*Y),r)
        ck('literal_positive_shear',tuple(dot(row,H) for row in Wp)==(F(1),*(v+2 for v in Y)) and min(Y)>-2 and all(v>0 for row in Wp for v in row),r)
        for s in contacts:
            x=mul(a,s); sl=b-sum(v*x[i] for i,v in l)
            ck('literal_contact_slack',sl==0 or sl>=F(1,8*D**2))
    ck('literal_determinant',determinant(W)**2==r**r*F(a)**(-2*D))
    ck('literal_translation_determinant',determinant(Wp)==determinant(W))
    for g,s in enumerate(contacts):
        e=[F(int(i==g)) for i in range(r)];t0=sum(e)
        p=tuple(a*sum(contacts[i][j]*e[i] for i in range(r))/t0 for j in range(D))
        ck('literal_dual_contact_map',p==mul(a,s) and dot(p,p)==a*a*D,D)
        ck('literal_dual_boundary',dot(e,e)==t0*t0)
    # Explicit near-corner configurations satisfy the proven cap comparison wherever feasible.
    rng=random.Random(44+N+len(clauses))
    for s in fallback:
        for _ in range(60):
            d=[eta*F(rng.randint(0,8),4) for j in range(D)];x=tuple(sj*(1-dj) for sj,dj in zip(s,d));e=sum(d)-D*eta
            own=all((1-c)*dj+c*sum(d)>=eta*K0 for dj in d)
            # independently compare original caps to deficits.
            lhs=[s[i]*x[i]+c*sum(s[j]*x[j] for j in range(D) if j!=i) for i in range(D)]
            ck('literal_cap_transform',own==all(v<=alpha*K0 for v in lhs),D)
            if own:
                ck('fallback_radius',e>=0 and dot(x,x)<=D*alpha*alpha)
                if e:ck('strict_fallback_radius',dot(x,x)<D*alpha*alpha)
            if satisfied(x,cuts) and dot(x,x)>=a*a*D:ck('literal_radius_exclusive',tuple(x) in {mul(a,u) for u in contacts})
    gamma=F(1,100*D*D);p2=D-F(1,1000*D**3)
    ck('expanded_ssc_rational_guard',p2>=D-gamma/(a*a*r-gamma))
    ck('constant_gap',alpha**(-2*D)>F(3,2))
    ck('actual_minimum_volume',determinant(W)**2==(r**r if solutions else r**r*alpha**(-2*D)))
# Width-4 role of the mode gate and genuine unsat/unique/multiple controls.
construct(3,[[(0,1),(1,1),(2,1)],[(1,-1)],[(2,-1)]])
construct(3,[[(0,1),(1,1),(2,1)],[(1,-1)],[(2,-1)],[(0,-1)]])
construct(2,[[(0,-1)],[(1,1)]])
construct(1,[])
construct(0,[[]])
# Exhaustive rational caps without SAT oracle assumptions.
D=7;eta=F(1,4*D);c=F(1,2*D);alpha=1-eta;K0=1+c*(D-1)
for d in product((F(0),eta,2*eta),repeat=D):
    e=sum(d)-D*eta;u=[x-eta for x in d]
    if all((1-c)*x+c*sum(d)>=eta*K0 for x in d):
        ck('exhaustive_cap_energy',e>=0 and sum(abs(x) for x in u)<=F(27,13)*e)
        deficit=2*alpha*e-sum(x*x for x in u)
        ck('exhaustive_radius_guard',deficit>=e/2 and (deficit==0)==(e==0))
for k in range(3,13):
    D=2**k-1;c=F(1,2*D);eta=F(1,4*D);alpha=1-eta;K0=1+c*(D-1)
    ck('all_dimension_cap_constants',eta*K0<2*c and 2*alpha>F(135,104)+F(1,2))
    ck('all_dimension_vertex_gap',6*F(1,100*D*D)<F(1,8*D*D))
    for a in [1,alpha]:
        gamma=F(1,100*D*D);ck('all_dimension_p_guard',D-F(1,1000*D**3)>=D-gamma/(a*a*(D+1)-gamma))
print(json.dumps({'checks':dict(sorted(counts.items())),'total':sum(counts.values())},sort_keys=True,indent=2))
