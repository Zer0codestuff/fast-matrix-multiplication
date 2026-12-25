from fractions import Fraction as F
import random,json
rng=random.Random(631)
def ch(j):
    x=F(2)**j
    return (x+1/x)/2
def sh(j):
    x=F(2)**j
    return (x-1/x)/2
tri=right=cap=prod=lift=0
for s4 in range(1,21):
    b=2*s4
    for r in range(s4,3*s4+1):
        for c in range(1,s4+1):
            if not abs(r-b)<c<r+b: continue
            co=(ch(r)*ch(b)-ch(c))/(sh(r)*sh(b))
            assert 0<co<=1
            si2=1-co*co
            assert si2<=sh(c)**2/sh(b)**2<=F(2)**(-2*s4)
            tri+=1
    assert sh(s4)/sh(2*s4)==1/(2*ch(s4))<=F(2)**(-s4)
    cap+=1
for r in range(1,30):
    for t in range(1,30):
        # Hyperbolic comparison cosh(s) at least cosh(r)cosh(t), perfectly rational.
        Cs=ch(r)*ch(t)+F(rng.randint(0,100),37)
        Ss2=Cs*Cs-1
        assert Ss2>=ch(r)**2*sh(t)**2
        assert sh(t)**2/Ss2<=1/ch(r)**2<=4*F(2)**(-2*r)
        right+=1
for _ in range(700):
    ls=[rng.randint(1,50) for _ in range(rng.randint(2,10))]
    weights=[F(x,sum(ls)) for x in ls]
    j=rng.randrange(len(ls)); co=F(rng.randint(80,100),100)
    assert weights[j]*co+1-weights[j]>=co
    prod+=1
for depth in range(1,12):
    # Finite-cover lifting ledger: each projected point has a finite suffix
    # height lower bound depending on coordinates already lifted. Lift backward.
    points=[(F(rng.randint(-9,9),3),) for _ in range(25)]
    for k in range(depth):
        def threshold(z):
            return sum(abs(x)**2 for x in z)+F(k,2)
        t=max(threshold(z) for z in points)+1
        points=[(t,)+z for z in points]
        assert all(z[0]>threshold(z[1:]) for z in points)
        assert len({z[0] for z in points})==1
        lift+=len(points)
    for k in range(depth):
        assert len({z[k] for z in points})==1
print(json.dumps(dict(hyperbolic_comparison_triangles=tri,right_angle_visibility=right,half_angle_caps=cap,product_angle=prod,compact_fixed_coordinate_lifts=lift),sort_keys=True,indent=2))
