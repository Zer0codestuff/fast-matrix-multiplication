from collections import defaultdict
from itertools import product
import json

# BCLR (Boyer--Dumas primary poster), extract the five terms when row 3
# and A21 vanish. All three polynomial factors have integer coefficients.
P=[
 (((0,0,1),),          ((3,0,1),),          ((0,0,-1),(1,0,-1))),
 (((0,0,1),(3,0,1)),   ((3,0,1),(0,1,1)),   ((0,0,1),(3,1,1))),
 (((3,0,1),),          ((2,0,1),(3,0,1)),   ((0,0,-1),)),
 (((3,0,1),(1,1,1)),   ((2,0,1),(0,1,-1)),  ((0,0,1),(2,1,1))),
 (((0,0,1),(1,1,1)),   ((3,0,1),(1,1,1)),   ((1,0,1),(3,1,-1))),
]
def gf(fn):return [fn(i//2,i%2) for i in range(4)]
def spec(I,K,J,rev=False):
    if not rev:
        return (gf(lambda i,k:(I[i],K[k])),gf(lambda k,j:(K[k],J[j])),gf(lambda i,j:(I[i],J[j])))
    K=K[::-1];J=J[::-1]
    return (gf(lambda j,k:(K[k],J[j])),gf(lambda k,i:(I[i],K[k])),gf(lambda j,i:(I[i],J[j])))
def tile(I,K,J,rev=False):
    idx=spec(I,K,J,rev)
    out=[]
    for T in P:
        p=tuple(tuple((idx[leg][q],deg,co) for q,deg,co in F) for leg,F in enumerate(T))
        if rev:p=(p[1],p[0],p[2])
        out.append(p)
    return out
def chain(x,y):return x&~y==0
def ref(I,K,J):
    return {((i,k),(k,j),(i,j)) for i,k,j in product(I,K,J) if chain(i,k) and chain(k,j)}
R=range(4)
ref0=ref(R,R,R)
a=ref((0,1),(0,1),(1,3))
b=ref((0,2),(2,3),(2,3))
assert len(ref0)==16 and len(a)==len(b)==6 and not a&b
left=sorted(ref0-a-b)
S=tile((0,1),(0,1),(1,3))+tile((0,2),(2,3),(2,3),True)
S.extend([(((a0,1,1),),((a1,0,1),),((a2,0,1),)) for a0,a1,a2 in left])
assert len(S)==14
support={(i,j) for i,j in product(R,repeat=2) if chain(i,j)}
D=defaultdict(int)
for U,V,W in S:
    assert all(t in support for F in (U,V,W) for t,d,c in F)
    for (a0,d0,c0),(a1,d1,c1),(a2,d2,c2) in product(U,V,W):
        D[((a0,a1,a2),d0+d1+d2)]+=c0*c1*c2
assert not any(v for (k,d),v in D.items() if d==0)
assert {k:v for (k,d),v in D.items() if d==1 and v}=={k:1 for k in ref0}
# Noncommutativity witness for the single-bit algebra:
# left(e00)*left(e01)-left(e01)*left(e00)=left(e01), rank 1.
print(json.dumps(dict(side=4,terms=len(S),degree0=0,degree1=16,degree2=sum(bool(v) for (a,d),v in D.items() if d==2),
    degree3=sum(bool(v) for (a,d),v in D.items() if d==3),leftover=left,packets=S,
    exact_tensor_power_bound='binom(m+2,2)*14^m on side 4^m; O(poly(m)*14^m) additions by separable linear transforms'),indent=2))
