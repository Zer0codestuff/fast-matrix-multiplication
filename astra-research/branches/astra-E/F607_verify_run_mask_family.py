#!/usr/bin/env python3
from fractions import Fraction as Q
from math import log2
from itertools import product
import contextlib,io,json
with contextlib.redirect_stdout(io.StringIO()):
 from F593_materialize_stride2_masks import make,mask,D

def bx(L,x):
    return x**(L+1)-7*x**L-2*x*x+18*x-10
def ax(L,x):
    return x**(L+1)-7*x**L+4*x+2
def bracket(f,L):
    ll,rr=Q(6),Q(7)
    assert f(L,ll)<0<f(L,rr)
    for i in range(80):
        mid=(ll+rr)/2
        if f(L,mid)<0:ll=mid
        else:rr=mid
    return ll,rr
def build_row(L,r,tpl):
    z={}
    for term in tpl:
        rs=[]
        for i,F in enumerate(term):
            supp=mask(F)
            if r[i]==L-1: supp &= ~D[i]
            if not supp:break
            rs.append(r[i]+1 if supp==D[i] else 0)
        else:
            assert sum(y>0 for y in rs)<=1
            g=max(rs)
            z[g]=z.get(g,0)+1
    return z
st,cl=make(12),make(0)
out=[]
for L in range(2,17):
    al,ah=bracket(ax,L);bl,bh=bracket(bx,L)
    assert ah<bl
    a,b=float((al+ah)/2),float((bl+bh)/2)
    if L<=5:
        for i in range(3):
            assert build_row(L,(0,0,0),st)=={0:4,1:3}
            for r in range(1,L-1):
                q=[0,0,0];q[i]=r
                assert build_row(L,q,st)=={0:4,1:2,r+1:1}
            q=[0,0,0];q[i]=L-1
            assert build_row(L,q,cl)=={0:2,1:4}
    eye=[1]*L;norm=[1]*L
    for m in range(256):
        eye=[6*eye[0]+eye[i+1] for i in range(L-1)]+[2*eye[0]]
        norm=[4*norm[0]+3*norm[1]]+[4*norm[0]+2*norm[1]+norm[i+1] for i in range(1,L-1)]+[2*norm[0]+4*norm[1]]
    out.append({'forbidden_run':L,'lookahead_base':a,'usual_dyadic_base':b,'gap_in_exponent':log2(b/a),
                'lookahead_dyadic_price_log256':log2(eye[0])/256,'usual_dyadic_price_log256':log2(norm[0])/256})
print(json.dumps(out,indent=1))
