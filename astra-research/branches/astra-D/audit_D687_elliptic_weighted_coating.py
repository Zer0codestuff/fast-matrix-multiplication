"""Finite positive-genus fixture for D687, not a tower-asymptotics proof."""
from itertools import product,combinations_with_replacement
import json, random

Q=64
P=0b1000011

def mul(a,b):
    v=0
    while b:
        if b&1:v^=a
        a<<=1
        if a&Q:a^=P
        b>>=1
    return v
M=[[mul(a,b) for b in range(Q)] for a in range(Q)]
assert all(len(set(M[a]))==Q for a in range(1,Q))
INV=[0]+[M[a].index(1) for a in range(1,Q)]

def xp(x,n):
    z=1
    for _ in range(n):z=M[z][x]
    return z

def elim(cols,nr):
    B={}
    for j,c in enumerate(cols):
        v=list(c);w=1<<j
        # coefficient vector stored separately where a weighted solve is needed.
        for i in range(nr):
            a=v[i]
            if not a:continue
            if i in B:
                row=B[i]
                v=[x^M[a][y] for x,y in zip(v,row)]
            else:
                B[i]=[M[INV[a]][x] for x in v]
                break
    return len(B)

def solve_columns(cols,target):
    B={}
    for j,c in enumerate(cols):
        v=list(c);w=[0]*len(cols);w[j]=1
        for i,a0 in enumerate(c):
            a=v[i]
            if not a:continue
            if i in B:
                row,lab=B[i];v=[x^M[a][y] for x,y in zip(v,row)]
                w=[x^M[a][y] for x,y in zip(w,lab)]
            else:
                B[i]=([M[INV[a]][x] for x in v],[M[INV[a]][x] for x in w])
                break
    v=list(target);w=[0]*len(cols)
    for i in range(len(v)):
        a=v[i]
        if a:
            row,lab=B[i]
            v=[x^M[a][y] for x,y in zip(v,row)]
            w=[x^M[a][y] for x,y in zip(w,lab)]
    assert not any(v)
    return w

def bases(d):
    return [(i,0) for i in range(d//2+1)] + [(i,1) for i in range(max(0,(d-3)//2+1))]
def ev(pt,d):
    x,y=pt
    return [M[xp(x,i)][y if j else 1] for i,j in bases(d)]

points=[(x,y) for x,y in product(range(Q),repeat=2) if M[y][y]^y==xp(x,3)]
assert len(points)==80 and points[0]==(0,0)
out=[]
for k in (3,8,16,20,24):
    d=k+2
    assert 3*d < len(points)-1
    base=[ev(T,d) for T in points]
    triple=[ev(T,3*d) for T in points]
    assert len(base[0])==d and elim(base,len(base[0]))==d
    assert len(triple[0])==3*d and elim(triple,3*d)==3*d
    w=[1]+solve_columns(triple[1:],triple[0])
    phi=[v[1:] for v,wt in zip(base[1:],w[1:]) if wt]
    assert len(phi)>k and all(any(v) for v in phi)
    r=random.Random(911+k)
    for _ in range(1000):
        fam=r.sample(phi,k)
        assert elim(fam,d-1)==k
    eq=0
    for a,b,c in combinations_with_replacement(range(d),3):
        value=0
        for wt,v in zip(w,base):
            value^=M[wt][M[v[a]][M[v[b]][v[c]]]]
        assert value==0
        eq+=1
    out.append(dict(K='GF(64)',curve='y^2+y=x^3',rational_eval_points=len(points),
        degree_D=d,k=k,retained_nonzero_nodes=len(phi),exact_basis_triple_equations=eq,
        k_family_checks=1000))
print(json.dumps(out,indent=2))
