from fractions import Fraction as Q
import json,itertools,math
from collections import defaultdict

# A disk fixture: K = unit disk, F = 3*2^((z1-3/5)/5)
# +4*2^((z2-4/5)/5). Exact global maximum at z=(3/5,4/5).
z=(Q(3,5),Q(4,5))
assert sum(t*t for t in z)==1
# c_i are 3*2^(-3/25), 4*2^(-4/25); lambda are 2^(3/25),2^(4/25)
powers=(Q(3,25),Q(4,25)); coeff_powers=(-powers[0],-powers[1])
assert all(p+c==0 for p,c in zip(powers,coeff_powers))
assert powers[1]-powers[0]==Q(1,25)
# The grouped cross-product normal equation, after division by
# lambda_1*c_1/(3), is 4 z1 - 3 z2 = 0. Ratio constraint:
# (z2-z1)/5=1/25. Solve the two linear equations independently.
assert 4*z[0]-3*z[1]==0
assert (z[1]-z[0])/5==Q(1,25)
a,b,c,d=Q(4),Q(-3),Q(-1,5),Q(1,5)
e,f=Q(0),Q(1,25)
det=a*d-b*c
assert det!=0
assert ((e*d-b*f)/det,(a*f-e*c)/det)==z
# Hessian norm <= 8*(ln2)^2/25 on disk (because |z_i-z0_i|<2).
# Gradient = ln2*z0, and z0·(z-z0)<=-||z-z0||²/2. Strict.
u=Q(1,3)
s=2*sum((u**(2*j+1)/Q(2*j+1) for j in range(12)),Q(0))
hi=s+2*u**25/(25*(1-u*u))
assert Q(69,100)<s<hi<Q(70,100)
assert 8*hi**2/25<s
# Radius 1 disk algebra: exact tangent inequality for any rational boundary
# point pair; interior point included. No float approximations.
tangent_count=0
for n in range(-30,31):
    t=Q(n,7)
    a0=(1-t*t)/(1+t*t); b0=2*t/(1+t*t)
    assert a0*a0+b0*b0==1
    for r in (Q(0),Q(1,2),Q(1)):
        y=(r*a0,r*b0)
        diff=(y[0]-z[0],y[1]-z[1])
        assert sum(a*b for a,b in zip(z,diff))<=-sum(d*d for d in diff)/2
        tangent_count+=1

# Exact symbolic monomial grouping for character separation; implement
# Q[r]/(r^n-p), not a claim all such quotients are cyclotomic Kummer fields.
# For n=3, p=2, x^3-2 irreducible. Group residues in its Q-basis.
p,n=2,3
def reduce_terms(terms):
    out=defaultdict(Q)
    for c,e in terms:
        a,b=divmod(e,n)
        out[b]+=Q(c)*Q(p)**a
    return {i:v for i,v in out.items() if v}
checks=0
for i in range(-8,9):
    for j in range(-8,9):
        # two cancelling terms in each character class
        terms=[(1,i),(-Q(1,2),i+3),(3,j),(-6,j-3)]
        assert reduce_terms(terms)=={}
        checks+=1
# Noncancelling expression can never be hidden by mixing classes.
assert reduce_terms([(1,0),(-1,1)])=={0:Q(1),1:Q(-1)}
# Primitive rational exponents and finite denominator enumeration.
# e | d, m divides 2e when beta^e lies in abelian cyclotomic field.
denom_checks=0
for e in range(1,21):
    for m in range(1,41):
        assert ((Q(e,m).denominator<=2) == ((2*e)%m==0))
        denom_checks+=1

# Literal graph grouping: each wire internal to one block contributes
# a nonzero local vector, cross-block dimensions multiply.
def graph_support(n,edges,dims,colors):
    links=[[] for _ in range(n)]
    for j,(u,v) in enumerate(edges):
        links[u].append(j);links[v].append(j)
    support=set(); grouped=set();cross=[]
    for a,b in ((0,1),(1,2),(2,0)):
        ds=1
        for j,(u,v) in enumerate(edges):
            if {colors[u],colors[v]}=={a,b}:ds*=dims[j]
        cross.append(ds)
    for assignment in itertools.product(*(range(d) for d in dims)):
        tup=tuple(tuple(assignment[e] for e in links[i]) for i in range(n))
        support.add(tup)
        # Compare grouped local tuples after dropping internal wires.
        s=[[],[],[]]
        for j,(u,v) in enumerate(edges):
            a,b=colors[u],colors[v]
            if a!=b:
                s[a].append(assignment[j]);s[b].append(assignment[j])
        grouped.add(tuple(tuple(q) for q in s))
    assert len(support)==math.prod(dims)
    assert len(grouped)==math.prod(cross)
    return math.prod(cross)
gr_checks=0
for n in (3,4,5):
    edges=[(i,(i+1)%n) for i in range(n)]
    for colors in itertools.product(range(3),repeat=n):
        if len(set(colors))!=3:continue
        for dims in (tuple(2 for _ in edges),tuple(1+(i%2) for i in range(n))):
            graph_support(n,edges,dims,colors)
            gr_checks+=1

result=dict(disk=dict(point=[str(a) for a in z],strict_hessian_bound=True,global_value=7,ratio_denominator=25,normal_equation_unique_solution=True,tangent_inequality_checks=tangent_count),symbolic_character_cancellation_checks=checks,denominator_checks=denom_checks,literal_graph_groupings=gr_checks)


# Joint relation algorithm fixture: functions (X,Y,sqrt(X²+Y²), X+Y,
# 2 sqrt(X²+Y²), X+2Y) on positive open cell. Represent exact samples
# with rational coordinates and rational hypotenuse so rank checks do
# not approximate irrational quantities; known identities persist
# formally by the displayed laws. Three vectors certify dimension 3.
from fractions import Fraction
def rrank(rows):
    a=[list(map(Q,v)) for v in rows]; n=len(a)
    k=0
    for j in range(len(a[0])):
        idx=next((i for i in range(k,n) if a[i][j]),None)
        if idx is None:continue
        a[k],a[idx]=a[idx],a[k]
        d=a[k][j];a[k]=[v/d for v in a[k]]
        for i in range(n):
            if i!=k and a[i][j]:
                c=a[i][j]; a[i]=[x-c*y for x,y in zip(a[i],a[k])]
        k+=1
        if k==n:break
    return k
samples=[]
for X,Y,R in ((3,4,5),(5,12,13),(8,15,17),(7,24,25),(20,21,29)):
    assert X*X+Y*Y==R*R
    samples.append((X,Y,R,X+Y,2*R,X+2*Y))
relations=[(-1,-1,0,1,0,0),(0,0,-2,0,1,0),(-1,-2,0,0,0,1)]
assert all(sum(a*b for a,b in zip(row,rel))==0 for row in samples for rel in relations)
assert rrank(samples)==3 and rrank(relations)==3
# Finite log profiles, infinite fibers in a compact rational parametric
# body with a kernel coordinate: the two profiles (1,0),(0,1) yield
# equal exponential value by swapping coordinates.
profile_points=set()
for k in range(101):
    t=Q(k,100)
    for a,b in ((1,0),(0,1)):
        z=(a,b,t)
        profile_points.add(z[:2])
assert len(profile_points)==2
assert sorted(profile_points)[0][0]+sorted(profile_points)[0][1]==1
result['semialgebraic_log_relation_controls']=dict(sample_rank=rrank(samples),independent_exact_relations=rrank(relations),samples=len(samples))
result['functional_profile_controls']=dict(sample_parameter_points=202,distinct_log_profiles=len(profile_points))
print(json.dumps(result,indent=2,sort_keys=True))
