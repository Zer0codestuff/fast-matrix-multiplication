from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import lcm
import json

c=Counter()

def wins(t, A, B):
    return A**t * B**(1-t)

def coin(a):
    return [(0,1-a),(1,a)]

for L in range(10,260):
    t=F(1,L)
    w=t/(1-t)
    A=t/(2-t); B=t/2
    A2=w/(2-w); B2=w/2
    a=t+t*t/2
    b=w+w*w/2
    mean=[]
    for state,tie in product(range(3),(1,2)):
        U=bool(state)
        g1=g2=ref1=ref2=left=right=F(0)
        obs=[]
        for (x,px),(y,py),(z,pz),(q,pq) in product(coin(A),coin(B),coin(A2),coin(B2)):
            m=0 if x else state
            goal=3-m if m else tie
            mid=goal if y else m
            end_mid=0 if z else mid
            other=3-goal
            end=other if q else end_mid
            r1=int(bool(m) and m!=goal)
            r2=int(bool(end_mid) and end_mid!=other)
            assert r1==int(U and not x)
            assert r2==int(y and not z)
            p=px*py*pz*pq
            g1+=p*r1; g2+=p*r2
            ref1+=p*U; ref2+=p*bool(mid)
            left+=p; right+=p*bool(end)
            delta=a*(r1-F(U,2))+b*(r2-F(bool(mid),2))
            if not (x or y or z or q):
                assert delta==(a-b)*F(U,2)
            obs.append((p,delta))
            c["conditional_two_coin_paths"]+=1
        assert left==1
        assert (g1,g2)==(U*(1-A),B*(1-A2))
        assert (ref1,ref2)==(int(U),(1-t)*U+B)
        assert right==F(1,2)+(1-2*t)*(F(U)-F(1,2))
        E=sum(p*d for p,d in obs)
        assert sum(p*(d-E)**2 for p,d in obs)<=32*t**3
        mean.append(E)
    assert mean[0]==mean[1] and mean[2]==mean[3]==mean[4]==mean[5]
    assert abs(mean[0]-mean[2])<=8*t**2
    assert abs(mean[0]+mean[2])<=32*t**3
    c["macro_second_order_ledgers"]+=1

# Rational sine recurrence f_{j+1}=2q f_j-f_{j-1}; stop just before
# first nonpositive. This is sin(j acos q)/sin(acos q) without numerics.
def profile(q):
    f=[F(0),F(1)]
    while f[-1]>0:
        f.append(2*q*f[-1]-f[-2])
        assert len(f)<100
    return f[1:-1]

for q in (F(1,2),F(3,4),F(9,10),F(19,20),F(39,40),F(79,80),F(159,160)):
    f=profile(q); H=len(f)
    for a,l,r in product((F(4,5),F(7,8),F(1),F(9,8)),
                         (F(1,10),F(1,7),F(1,3)),
                         (F(1,8),F(1,6),F(2,5))):
        a_minus=1-2*l+2*l*q
        a_plus=1-2*r+2*r*q
        pminus=a_plus/(a*a*a_minus+a_plus)
        pplus=1-pminus
        # The two coordinate shifts are correlated unless l==r.
        cut=Counter()
        for v,p,z in [(-1,pminus,l),(1,pplus,r)]:
            cut[-1,v]+=p*z; cut[1,v]+=p*z; cut[0,v]+=p*(1-2*z)
        assert pminus*a_minus*a==pplus*a_plus/a
        scale=q*(pminus*a_minus*a+pplus*a_plus/a)
        clamp=lambda k:f[k-1] if 1<=k<=H else F(0)
        def val(i,j):
            return clamp(i)*a**j*clamp(j)
        for i,j in product(range(1,H+1),repeat=2):
            assert sum(p*val(i-u,j-v) for (u,v),p in cut.items())>=scale*val(i,j)
            c["two_dimensional_clamps"]+=1

def idx(n):
    return range(n)

# Coefficient-level ordinary tile routing. Each full product has independent
# A rows, B contraction entries and global result C. Compare full tensor.
for H in (2,3):
    for i,j in product(range(1,H+1),repeat=2):
        N=4
        U=N*2**(i-1)
        V=N*2**(H-i)
        K=2**(j-1)
        expected=Counter({(r,s,k):1 for r,s,k in product(idx(U),idx(V),idx(K))})
        tape=Counter()
        L=2
        for rp,sp in product(idx(L),repeat=2):
            for r,s,k in product(idx(U//L),idx(V//L),idx(K)):
                tape[r+rp*(U//L),s+sp*(V//L),k]+=1
        assert tape==expected
        for u,v in product((-1,0,1),repeat=2):
            if 1<=i-u<=H and 1<=j-v<=H:
                tile_U=2**(1+u)*2**(i-u-1)
                tile_V=2**(1-u)*2**(H-(i-u))
                tile_K=2**(1+v)*2**(j-v-1)
                assert (tile_U,tile_V,tile_K)==(U//2,V//2,2*K)
                c["grade_shape_identities"]+=1
        c["routed_ordered_coefficients"]+=len(tape)

# Two holding row tiles and two contracted tiles: every independent panel
# interval yields only its own expected output-row/contraction incidence.
for U,V,K in product((4,6),(4,6),(1,2,3)):
    R,C=U//2,V//2
    # Index of each nonzero primitive term after separate interval routing.
    actual=Counter()
    for rr,ss,k in product(idx(R),idx(C),idx(K)):
        interval=(rr*C+ss)*K+k
        for r,s in product(idx(U),idx(V)):
            if r//2!=rr or s//2!=ss:
                continue
            actual[r,s,interval//K,interval%K]+=1
    expected=Counter({(r,s,(r//2)*C+s//2,k):1 for r,s,k in product(idx(U),idx(V),idx(K))})
    assert actual==expected
    c["independent_interval_coefficients"]+=len(actual)

# Extraction-before-exact-return smoke test.  Delta_2 -> t^e Delta_2+err;
# wrapper swaps the source/catalyst diagonal legs, sharing one catalyst
# coordinate across powers and projecting it only at the end.
for m in range(1,7):
    e=3
    out=Counter()
    for j in product(range(2),repeat=m):
        for d in (0,1):
            js=(d,)+j[:-1]
            if j[-1]!=0:
                continue
            for i in product(range(2),repeat=m):
                if i[-1]!=0:
                    continue
                dd=e*m+sum(a!=b for a,b in zip(i,j))
                if dd==e*m:
                    out[(d,)+i[:-1],js,js]+=1
    expected=Counter({(j,j,j):1 for j in product(range(2),repeat=m)})
    assert out==expected
    c["power_return_coefficients"]+=len(out)

a=F(2,7)
assert 1-2*a==a*F(3,2)==F(3,7)
assert 6-2*F(10,7)==1+F(3,2)*F(10,7)==F(22,7)
print(json.dumps(dict(c),sort_keys=True, indent=2))
