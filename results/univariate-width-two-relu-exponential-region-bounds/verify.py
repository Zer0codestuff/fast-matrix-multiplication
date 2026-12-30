#!/usr/bin/env python3
"""Exact finite controls for a scalar piecewise-affine geometry theorem."""
from fractions import Fraction as F
from collections import Counter
import json
from itertools import product
from random import Random

def r(x):
    return max(0,x)

def G(x):
    a,b=r(x),r(1-x)
    return 14*(r(4-2*a-b)+r(F(1,2)+a-2*b))-38

def expanded(x,k):
    z=(x,)
    for i in range(k):
        a,b=(r(z[0]),r(1-z[0])) if i==0 else (r(14*(z[0]+z[1])-38),r(39-14*(z[0]+z[1])))
        z=(r(4-2*a-b),r(F(1,2)+a-2*b))
    return 14*(z[0]+z[1])-38

def branch_controls():
    pts=list(map(F,[-3,0,F(1,2),1,2,4]))
    values=list(map(F,[-38,4,-3,11,-3,25]))
    assert [G(x) for x in pts]==values
    branches=[(F(-1,2),F(0)),(F(0),F(1,2)),(F(1,2),F(3,4)),(F(3,2),F(2)),(F(2),F(5,2))]
    inv=[]
    for i,(l,h) in enumerate(branches):
        a,b=G(l),G(h)
        assert sorted((a,b))==[-3,4]
        assert a==(-3 if i%2==0 else 4)
        inv.append((l-(h-l)*a/(b-a),(h-l)/(b-a)))
        for j in range(9):
            x=l+(h-l)*F(j,8)
            assert G(x)==a+(b-a)*F(j,8)
    current=[(F(0),F(1))]
    counts=[]
    direct=0
    for k in range(1,7):
        current=[(u+v*a,v*b) for u,v in current for a,b in inv]
        intervals=[]
        roots=[]
        for u,v in current:
            x,y=u-3*v,u+4*v
            assert -3<=min(x,y)<max(x,y)<=4
            intervals.append((min(x,y),max(x,y)))
            roots.append(u)
            # Directly evaluate the literal network at both ends plus the
            # strict root. Exact arithmetic; no sign tolerance.
            assert expanded(x,k)==-3
            assert expanded(y,k)==4
            assert expanded(u,k)==0
            direct+=3
        intervals.sort()
        assert all(a[1]<=b[0] for a,b in zip(intervals,intervals[1:]))
        assert len(set(roots))==len(current)==5**k
        counts.append(len(current))
    assert 5**4>2**9-1
    return dict(base_branch_interpolation_checks=45,depths=[2*k for k in range(1,7)],disjoint_intervals=counts,actual_network_evaluations=direct,depth8_new_lower=625,depth8_prior_claim=511)

# a+b*beta where beta^2=beta+4. Exact comparisons.
def add(x,y):
    return (x[0]+y[0],x[1]+y[1])
def mul(x,y):
    a,b=x;c,d=y
    return (a*c+4*b*d,a*d+b*c+b*d)
def nonnegative(x):
    a,b=x
    c,d=2*a+b,b
    if c>=0 and d>=0:return True
    if c<=0 and d<=0:return c==d==0
    if c>0:return c*c>=17*d*d
    return 17*d*d>=c*c
def le(x,y):
    return nonnegative((y[0]-x[0],y[1]-x[1]))

def sub(p,q):return tuple(a-b for a,b in zip(p,q))
def vadd(p,q):return tuple(a+b for a,b in zip(p,q))
def neg(p):return tuple(-a for a in p)
def scale(p,t):return tuple(a*t for a in p)
def edge_intersection(edge):
    """Actual exact interval of the parametrized edge in Q."""
    p,d,l,h=edge
    for a,b in zip(p,d):
        if b==0:
            if a<=0:return None
            continue
        t=-F(a,b)
        if b>0:l=t if l is None else max(l,t)
        else:h=t if h is None else min(h,t)
    if l is not None and h is not None and l>=h:return None
    return l,h
def chain(vertices,first,last):
    if not vertices:
        return [((F(1),F(2)),first,None,None)]
    return [(vertices[0],neg(first),None,F(0))]+[(p,sub(q,p),F(0),F(1)) for p,q in zip(vertices,vertices[1:])]+[(vertices[-1],last,F(0),None)]
def generic(edges):
    for p,d,l,h in edges:
        if not any(d):return False
        for t in (l,h):
            if t is not None and 0 in vadd(p,scale(d,t)):return False
        # Reject any support line containing the origin.
        if p[0]*d[1]==p[1]*d[0]:return False
        if d[0]==0 or d[1]==0:return False
    return True
def clip_chain(edges):
    arcs=[]
    current=None
    for index,e in enumerate(edges):
        q=edge_intersection(e)
        if q is None:
            current=None
            continue
        l,h=q
        if current is not None and index==current[-1][0]+1:
            edge=edges[current[-1][0]]
            prevh=current[-1][2]
            # Both clips include the common old vertex in their interior
            # (relative to the full chain) iff its coordinates are positive.
            connected=(prevh==edge[3] and l==e[2] and
                       prevh is not None and l is not None and
                       all(z>0 for z in vadd(e[0],scale(e[1],l))))
        else:connected=False
        if not connected:
            current=[]
            arcs.append(current)
        current.append((index,l,h))
    return arcs

def check_chain(edges,kind):
    assert generic(edges)
    arcs=clip_chain(edges)
    flat=[i for arc in arcs for i,l,h in arc]
    assert len(set(flat))==len(flat)<=len(edges)
    total=(0,0); boundary=0
    for arc in arcs:
        i,l,h=arc[0]
        j,ll,hh=arc[-1]
        ends=(l is not None)+(hh is not None)
        assert 0<=ends<=2
        boundary+=ends
        # Every finite clipped endpoint is on a positive axis, not an old
        # vertex, and one-piece bounded components have distinct axis exits.
        points=[]
        if l is not None:
            p,d,_,_=edges[i]
            points.append(vadd(p,scale(d,l)))
        if hh is not None:
            p,d,_,_=edges[j]
            points.append(vadd(p,scale(d,hh)))
        for point in points:
            assert sorted(point)[0]==0 and sorted(point)[1]>0
        if len(arc)==1 and ends==2:
            assert (points[0][0]==0)!=(points[1][0]==0)
        if len(arc)==1:
            w=[(1,0),(2,0),(0,1)][ends]
        else:
            w=(len(arc)+ends,0)
        assert le(w,(0,len(arc)))
        total=add(total,w)
    if kind=="discounted_convex":
        assert boundary<=4
        if len(arcs)==3:
            assert all(len(arc)==1 for arc in arcs)
            assert boundary==4
        budget=(4,1)
    else:
        budget=(0,len(edges))
    assert le(total,budget)
    return len(arcs),boundary,total

def geom_controls():
    R=Random(261230)
    stats=Counter()
    shapes=Counter()
    for _ in range(20000):
        a,b,c,d=(R.randint(-8,8) for j in range(4))
        if a*d==b*c:continue
        t=(R.randint(-20,20),R.randint(-20,20))
        x,y=R.randint(1,8),R.randint(1,8)
        m=lambda p:(a*p[0]+b*p[1],c*p[0]+d*p[1])
        v=lambda p:vadd(m(p),t)
        E=chain([v((0,y)),v((x,0))],m((-1,0)),m((0,-1)))
        if not generic(E):continue
        k,h,w=check_chain(E,"discounted_convex")
        stats["discounted_convex"]+=1
        shapes[(k,h)]+=1
    for e in range(1,11):
        for _ in range(1000):
            vertices=[(R.randint(-20,20),R.randint(-20,20)) for j in range(e-1)]
            E=chain(vertices,(R.randint(-6,6),R.randint(-6,6)),(R.randint(-6,6),R.randint(-6,6)))
            if not generic(E):continue
            check_chain(E,"ordinary")
            stats["ordinary_piece_ledgers"]+=1
    # Finite combinatorial checks of the local weight inequalities, including
    # the equality pattern for a special chain's 3 children.
    z=0
    for e in range(1,12):
        for s in range(1,e+1):
            for ends in range(3):
                w=[(1,0),(2,0),(0,1)][ends] if s==1 else (s+ends,0)
                assert le(w,(0,s))
                z+=1
    assert add((4,0),(0,1))==mul((0,1),(0,1))
    assert all(le(w,(4,1)) for w in [(0,2),(4,1),(5,0)])
    # An explicit affine image of the canonical convex chain realizes
    # the three-child equality. Random integer cases seldom hit this.
    extremal=chain([(-1,4),(4,-1)],(1,2),(2,1))
    k,h,w=check_chain(extremal,"discounted_convex")
    assert (k,h,w)==(3,4,(4,1))
    stats["explicit_three_child_equality"]+=1
    shapes[(k,h)]+=1
    return dict(stats,local_integer_inequalities=z,discounted_clip_shapes={str(k):v for k,v in sorted(shapes.items())})

if __name__=="__main__":
    print(json.dumps({"branch":branch_controls(),"geometry":geom_controls()},indent=2,sort_keys=True))
