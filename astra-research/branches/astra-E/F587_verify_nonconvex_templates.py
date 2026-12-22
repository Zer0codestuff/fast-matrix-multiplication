from itertools import product
from math import log
import contextlib,io,json
with contextlib.redirect_stdout(io.StringIO()):
    from F573_verify_cyclic_mixed_scc import STRASSEN
# Convert ordinary C 2x2 factor to trace order and embed old row/col indices.
A=[]
for uu,vv,ww in STRASSEN:
    u=tuple(uu)+(0,0)
    v=tuple(vv)
    wt=tuple(ww[2*i+j] if i<2 else 0 for j,i in product(range(2),range(3)))
    A.append((u,v,wt))
for k,j in product(range(2),repeat=2):
    A.append((tuple(int(i==4+k) for i in range(6)),
              tuple(int(i==2*k+j) for i in range(4)),
              tuple(int(i==3*j+2) for i in range(6))))
B=[(v,w,u) for u,v,w in A]
def check(shape,terms):
    a,b,c=shape; n=0
    for A0,B0,C0 in product(range(a*b),range(b*c),range(c*a)):
        i,k=divmod(A0,b);l,j=divmod(B0,c);h,g=divmod(C0,a)
        assert sum(u[A0]*v[B0]*w[C0] for u,v,w in terms)==int(i==g and j==h and k==l)
        n+=1
    return n
checked=check((3,2,2),A)+check((2,2,3),B)

def cost(n,ratios):
    score=n[0]*n[1]*n[2];W=1
    while min(n)>4:
        W*=11
        n=tuple((a+b-1)//b for a,b in zip(n,ratios))
        score=min(score,W*n[0]*n[1]*n[2])
    return score
out=[]
for d in (16,32,64,128,256,512):
    mid=(6**(d//2),2**d,6**(d//2))
    match=(3**d,2**d,2**d)
    exact=min(cost(mid,(3,2,2)),cost(mid,(2,2,3)))
    out.append((d,log(exact)/d,log(cost(match,(3,2,2)))/d,log(11**d)/d))
gap=log(12)-log(12/11)*log(6)/(2*log(3))-log(11)
assert gap>0 and abs(out[-1][1]-log(11)-gap)<.005
da=(log(3),log(2),log(2)); db=da[::-1];m=7
path=lambda t:tuple(t*a+(1-t)*b for a,b in zip(da,db))
def pure(x,d):return sum(x)-log(12/11)*min(q/y for q,y in zip(x,d))
for i in range(m):
    mid=path((i+.5)/m)
    assert min(pure(mid,path(j/m)) for j in range(m+1))>log(11)+1e-8
print(json.dumps({'Brent_eq':checked,'midpoint_gap_natural_log':gap,
                  '8_phase_well_midpoints':m,'matched_exact_integer_cost_samples':out},indent=2))
