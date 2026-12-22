"""Balanced local projective nodes and exact twisted interpolation replay."""
from itertools import combinations
from fractions import Fraction as F
from pathlib import Path
import math
import random
import sys
import json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'f280-replay'))
from check_pole_occupancy import fold_top,mul,rem

def vp(x,q):
    x=F(x)
    if not x:return math.inf
    n,d=x.numerator,x.denominator
    z=0
    while n%q==0:n//=q;z+=1
    while d%q==0:d//=q;z-=1
    return z

def min_v(x,q):
    return min(vp(a,q) for a in x)

def split(n,f):
    return [n//f+int(j<n%f) for j in range(f)]

def balanced(q,m):
    points=[]
    def visit(r,inf,mod,qty):
        if qty==1:
            points.append((1,r) if inf else (r,1))
        elif qty:
            for j,c in enumerate(split(qty,q)):
                visit(r+mod*j,inf,mod*q,c)
    for i,c in enumerate(split(m,q+1)):
        visit(i if i<q else 0,i==q,q,c)
    return points

def target(q,m):
    n=q+1
    ans=0
    while n<m:
        ans+=(m+n-1)//n-1
        n*=q
    return ans

def dist(p,r,q):
    return vp(p[0]*r[1]-p[1]*r[0],q)

def collision(points,q):
    de=[0]*len(points)
    for (i,p),(j,r) in combinations(enumerate(points),2):
        v=dist(p,r,q)
        assert v>=0 and v<math.inf
        de[i]+=v
        de[j]+=v
    return de

def scale(a,c):
    return [x*c for x in a]

def add(a,b):
    v=[0]*max(len(a),len(b))
    for arr in (a,b):
        for i,x in enumerate(arr):v[i]+=x
    return v

def power(a,n,f):
    out=[F(1)]
    for _ in range(n):
        out=rem(mul(out,a),f)
    return rem(out,f)

def hom_filter(points,i,t,f):
    a,b=points[i]
    out=[F(1)]
    for j,(aa,bb) in enumerate(points):
        if i!=j:
            z=bb*a-aa*b
            out=rem(mul(out,scale(add(scale(t,bb),[-aa]),F(1)/z)),f)
    return rem(out,f)

def replay_algebra(q,k):
    f=fold_top(k)
    e=len(f)-1
    m=2*e-1
    points=balanced(q,m)
    depths=collision(points,q)
    output=[hom_filter(points,i,[F(0),F(1)],f) for i in range(m)]
    for n in range(m):
        z=[0]
        for (a,b),c in zip(points,output):
            z=add(z,scale(c,F(a**n*b**(m-1-n))))
        assert z==rem([0]*n+[1],f)
    t=[F(0),F(1)]
    it=scale(f[1:],F(-1,f[0]))
    assert rem(mul(t,it),f)==[1]+[0]*(e-1)
    for qs,sh in [(F(q**3),F(2,q)),(F(1,q),F(1,q*q))]:
        wp=[(qs*a+sh*b,b) for a,b in points]
        w=[sh,qs]
        for i,((a,b),c) in enumerate(zip(points,output)):
            assert hom_filter(wp,i,w,f)==c
            ell=e-1 if vp(a,q)==0 else 0
            x=rem(mul(it,power(t,ell,f)),f)
            assert min_v(x,q)==0
            ax=rem(mul(x,scale(t,q*q)),f)
            bx=rem(mul(x,scale(t,F(1,q))),f)
            assert ax==scale(power(t,ell,f),q*q)
            assert bx==scale(power(t,ell,f),F(1,q))
            mon=a**ell*b**(e-1-ell)
            assert vp(mon,q)==0
            # (ab)^-1 = q^-1 t^-2 inside the algebra.
            observed=scale(rem(mul(c,power(it,2,f)),f),F(1,q)*(q*q*mon)*(F(1,q)*mon))
            assert min_v(observed,q)==-depths[i]
    return e,m,max(depths)

def main():
    rng=random.Random(282)
    trees=0
    random_count=0
    table=[]
    for q in [2,3,5,7,11,13]:
        for m in range(1,159):
            nodes=balanced(q,m)
            assert len(nodes)==m and max(collision(nodes,q))==target(q,m)
            trees+=1
        for n in range(2,79):
            p=[(x,1) for x in rng.sample(range(-10_000,10_000),n)]
            if n>3:p[-1]=(1,0)
            assert max(collision(p,q))>=target(q,n)
            random_count+=1
    for q,k in [(2,2),(2,3),(5,3),(7,3),(11,4)]:
        e,m,dep=replay_algebra(q,k)
        table.append({'q':q,'e':e,'m':m,'depth':dep})
    print(json.dumps({'status':'PASS','balanced_trees':trees,
                      'unbalanced_trees':random_count,'algebra_checks':table},indent=2))

if __name__=='__main__':main()
