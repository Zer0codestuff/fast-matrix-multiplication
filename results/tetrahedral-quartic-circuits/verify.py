#!/usr/bin/env python3
"""Exact analytic numerical certificate and literal pair-table controls."""
from fractions import Fraction as F
from itertools import product
import json
a,b=F(99,70),F(7,6)
x=2-a/b
assert a*a>2 and b*b<2 and 1<=b<a and F(1,2)<x<1
assert x==F(193,245) and a/b==F(297,245)
base=1+x+1/(4*x)
residual=F(1799,500)-base
assert residual>0 and 95*residual*residual>(12*a/b)**2
# Four independent local coefficient banks with incidence order increasing.
# K(x1,x2,x3,x4) replaces labels on matching edges (14,23),
# hence x1=x4 and x2=x3 for the original matching.
# Use an arbitrary dense signed piece and its residual; verify both
# cuts, including cancellation outside the original graph support.
n=2; V=range(n)
neighbors=[[j for j in range(4) if j!=i] for i in range(4)]
match=(3,2,1,0)
def K(idx):return int(idx[0]==idx[3] and idx[1]==idx[2])
def arbitrary(idx):
    a,b,c,d=idx
    return ((17*a+11*b+5*c+3*d+7*a*d+4*b*c)%9)-4
def pieces(idx):return (arbitrary(idx),K(idx)-arbitrary(idx))

def local_form(cut,side,indices,label,which,piece):
    # For each cut, use a literal coordinate factorization across
    # the two half-edge indices belonging to cut[:2].  Test both
    # which side has the coordinate factor and which side has
    # the dense coefficient factor.
    cross=[None]*4
    for i,j in zip(cut[:2],label):
        cross[i]=j
    here=tuple(cut[2*side:2*side+2])
    if side==0:
        if which==0:return int(tuple(indices)==tuple(label))
        # alternate factorization with labels on second side instead
        if which==1:
            for i,j in zip(cut[:2],indices):cross[i]=j
            for i,j in zip(cut[2:],label):cross[i]=j
            return pieces(cross)[piece]
    if which==1:return int(tuple(indices)==tuple(label))
    for i,j in zip(cut[2:],indices):cross[i]=j
    return pieces(cross)[piece]

count=0; cancelled=0
for entries in product(list(product(V,repeat=3)),repeat=4):
    e=[dict(zip(neighbors[i],entries[i])) for i in range(4)]
    half=tuple(e[i][match[i]] for i in range(4))
    # Equality on the four unreplaced edges.
    ok=all(e[i][j]==e[j][i] for i in range(4) for j in range(i+1,4)
           if match[i]!=j)
    expected=int(ok)*K(half)
    for cut in [(0,1,2,3),(0,2,1,3)]:
        # Internal edges enforce equality separately on the two sides;
        # surviving cross edges are exactly the other matching.
        L,R=cut[:2],cut[2:]
        inside=all(e[i][j]==e[j][i] for i,j in (L,R))
        outside=all(e[i][j]==e[j][i] for i in L for j in R if match[i]!=j)
        for which in (0,1):
            values=[]
            for piece in (0,1):
                value=0
                for label in product(V,repeat=2):
                    g=local_form(cut,0,[half[i] for i in L],label,which,piece)
                    h=local_form(cut,1,[half[i] for i in R],label,which,piece)
                    value+=int(inside and outside)*g*h
                assert value==int(ok)*pieces(half)[piece]
                values.append(value);count+=1
            assert sum(values)==expected
            if expected==0 and values[0]!=0:cancelled+=1
assert count==32768
print(json.dumps({'tilted_ratio':str(a/b),'rectangular_weight':str(x),'positive_residual':str(residual), 'squared_margin':str(95*residual**2-(12*a/b)**2),
                  'literal_coefficient_positions':count,
                  'explicit_offsupport_cancellations':cancelled},sort_keys=True,indent=2))
