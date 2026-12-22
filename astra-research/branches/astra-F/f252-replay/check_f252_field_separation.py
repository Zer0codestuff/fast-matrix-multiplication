#!/usr/bin/env python3
from pathlib import Path
src=Path(__file__).parent.parent/'f242-replay'/'check_f242.py'
prefix=src.read_text().split('def enumerate_small(',1)[0]
exec(compile(prefix,str(src),'exec'))
def plusmat(A,B,t=1):return [[u+t*v for u,v in zip(a,b)] for a,b in zip(A,B)]
def det3(A):return sum(A[0][i]*(A[1][(i+1)%3]*A[2][(i+2)%3]-A[1][(i+2)%3]*A[2][(i+1)%3]) for i in range(3))
def mtl(m,v):
    return [x[0] for x in mm(m,[[a] for a in v])]
def mulalg(x,y,f):
    return (dive(pell(x,y),f)[1]+[Q(0)]*3)[:3]
T=[[Q(-1),Q(-1),Q(0)],[Q(-1),Q(0),Q(-1)],[Q(0),Q(-1),Q(0)]]
S=plusmat([[2*v for v in a] for a in ident(3)],mm(T,T),-1)
assert S==[[0,-1,-1],[-1,0,0],[-1,0,1]]
assert max(abs(x) for A in [T,S] for a in A for x in a)==1
f=cpoly(T);assert f==[-1,-2,1,1]
v=[1,0,0];P=tr([v,mtl(T,v),mtl(mm(T,T),v)])
assert abs(det3(P))==1 and mm(T,P)==mm(P,companion(f))
K=[[mulalg([int(i==b) for b in range(3)],[int(j==b) for b in range(3)],f)[2] for j in range(3)] for i in range(3)]
assert abs(det3(K))==1
def rem2(a,b):
    while a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
    return a
def irreducible2(c):
    degree=c.bit_length()-1
    return all(rem2(c,h)!=0 for j in range(1,degree//2+1) for h in range(1<<j,1<<(j+1)))
assert irreducible2(sum((int(a)&1)<<i for i,a in enumerate(f)))
fixtures=[]
for d in range(3,10):
    c=next(c for c in range(1<<d,1<<(d+1)) if irreducible2(c))
    H=[Q(c>>i&1) for i in range(d)]
    L=2*(1+4**d*d*(d+1)**(d-1))
    G=prod_tags([L*i for i in range(1,d+1)])
    F=plus(G,H)
    roots=[]
    for i in range(1,d+1):
        a,b=Q(L*(4*i-1),4),Q(L*(4*i+1),4)
        l,r=val(F,a),val(F,b)
        assert l*r<0
        assert val(G,a)*l>0 and val(G,b)*r>0
        roots.append((str(a),str(b)))
    assert irreducible2(sum((int(x)&1)<<i for i,x in enumerate(F)))
    fixtures.append(dict(d=d,irreducible_mod2_bitword=c,root_intervals=len(roots),linear_rank_ratio_numerator=3*(2**d-1),linear_rank_ratio_denominator=3*(2**(d-1))-1))
print(json.dumps(dict(status='PASS',ternary_fixture=dict(poly=list(map(int,f)),krylov_det=int(det3(P)),pairing_det=int(det3(K)),T=[[int(x) for x in a] for a in T],S=[[int(x) for x in a] for a in S]),uniform_fixtures=fixtures),indent=2))
