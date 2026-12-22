#!/usr/bin/env python3
"""Independent full rational specialization and GF(16) identity interpolation."""
from pathlib import Path
from itertools import product
from math import comb, prod
from collections import Counter
from hashlib import sha256
from fractions import Fraction as Q
import json,re

root=Path(__file__).resolve().parent
def pinned(path,want):
    raw=path.read_bytes()
    assert sha256(raw).hexdigest()==want
    return json.loads(raw)
h0='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
D=pinned(root/'verify-D1069-DPS48-independent-vertex-integral-laurent.json',h0)['slot_factors']
h1='4d31b2a0f0684b9073c9e9cf9a3cfe0b9e5f4fc3808ef7c49669637f755e399d'
base=pinned(root/'verify-D961-DPS48-universal-binary-residual.json',h1)
target={256*(4*i+j)+16*(4*j+k)+(4*k+i) for i,j,k in product(range(4),repeat=3)}
def addr(i,j,k):return 256*i+16*j+k
def mul(x,y):
    z=0
    while y:
        if y&1:z^=x
        x<<=1
        if x&16:x^=19
        y>>=1
    return z
def powf(x,a):
    z=1
    for _ in range(a):z=mul(z,x)
    return z
assert all(powf(x,15)==1 for x in range(1,16))
def inv(x):
    assert x
    return powf(x,14)
def evalQ(pair):
    e,terms=pair
    return Q(sum(v*(-1)**sum(a) for a,v in terms),prod(x**k for x,k in zip((-1,-2)*3,e)))
def eval16(pair,s):
    e,terms=pair
    t=1^s
    n=0
    for (a,_,c),v in terms:
        if v&1:n^=powf(t,a+c)
    d=mul(powf(t,e[0]+e[4]),powf(s,e[1]+e[5]))
    assert e[3]==0
    return mul(n,inv(d))
def each(V):
    return product(*(tuple((i,v) for i,v in enumerate(row) if v) for row in V))
def exactR():
    E=[Q(0)]*4096;R=E.copy()
    for r,atom in enumerate(D):
        U=[[evalQ(x) for x in row] for row in atom]
        assert all(any(row) for row in U)
        dest=E if r<32 else R
        for (i,u),(j,v),(k,w) in each(U):dest[addr(i,j,k)]+=u*v*w
    assert all(x.denominator==1 for x in R+E)
    assert all(E[k]+R[k]==(k in target) for k in range(4096))
    return E,R
E,R=exactR()
binR=[r.numerator%2 for r in R]
nativeBin={k for k,v in base['full_integral_nonzero_residual'] if v%2}
assert {k for k,v in enumerate(binR) if v}==nativeBin
def rank(V):
    B={}
    for x in V:
        while x:
            i=x.bit_length()-1
            if i in B:x^=B[i]
            else:B[i]=x;break
    return len(B)
def tucker(P,T):
    K=[]
    for a in range(3):
        q=[]
        for i in P[a]:
            words=0
            for j,u in enumerate(P[(a+1)%3]):
                for k,v in enumerate(P[(a+2)%3]):
                    b=[0]*3;b[a]=i;b[(a+1)%3]=u;b[(a+2)%3]=v
                    words|=T[addr(*b)]<<(len(P[(a+2)%3])*j+k)
            q.append(words)
        K.append(rank(q))
    return K
P=base['binary_concise_axes']
assert tucker([range(16)]*3,binR)==tucker(P,binR)==[8]*3
assert {(i,j,k) for i,j,k in product(range(8),repeat=3) if binR[addr(P[0][i],P[1][j],P[2][k])]}==set(map(tuple,base['binary_concise_support']))
def degree_and_order(pair):
    e,L=pair
    assert e[3]==0
    v=Counter()
    for (a,_,c),n in L:
        if n&1:
            for k in range(a+c+1):
                if comb(a+c,k)&1:v[k]^=1
    K=[k for k,x in v.items() if x]
    return None if not K else (max(K),min(K),e[0]+e[4],e[1]+e[5])
bounds=[];orders=[]
# Each slot is reduced using its actual polynomial coordinate degrees;
# a common denominator (1+s)^p s^q is used only for the interpolation bound.
for atom in D:
    ed=[]
    for row in atom:
        A=[x for q in row if (x:=degree_and_order(q)) is not None]
        assert A and len({(x[2],x[3]) for x in A})==1
        ed.append((max(x[0] for x in A),min(x[1] for x in A),A[0][2],A[0][3]))
    a,b,p,q=map(sum,zip(*ed));bounds.append((a,p,q));orders.append(b-q)
p=max(x[1] for x in bounds);q=max(x[2] for x in bounds)
degree=max([p+q]+[a+p-pi+q-qi for a,pi,qi in bounds])
assert degree<=13 and orders[32:]==[-2]*16
assert min(orders[:32])>=0
for s in range(2,degree+3):
    V=[0]*4096
    for atom in D:
        for (i,u),(j,v),(k,w) in each([[eval16(x,s) for x in row] for row in atom]):
            V[addr(i,j,k)]^=mul(u,mul(v,w))
    assert all(z==(i in target) for i,z in enumerate(V))
# At s=0 each exterior term has denominator a unit and is its rational reduction.
E0=[0]*4096
for atom in D[:32]:
    U=[]
    for row in atom:
        ds=[e for e,L in row]
        assert all(e[1]==e[3]==e[5]==0 for e in ds)
        U.append([sum(v for _,v in L)%2 for _,L in row])
    for (i,_),(j,_),(k,_) in each(U):E0[addr(i,j,k)]^=1
assert all(E0[k]==E[k].numerator%2 for k in range(4096))
assert all(E0[k]^(k in target)==binR[k] for k in range(4096))
F=root.parent/'astra-F'/'f422-replay'
log=(F/'F424_h17_logged.log').read_text()
terminals=[]
for line in log.splitlines():
    if not line.startswith('terminal failed'):continue
    M=re.fullmatch(r'terminal failed capacity (\d+) has (\d+) labels (.*)',line)
    cap,nb=map(int,M.groups()[:2])
    A=set(map(int,M[3].split()))
    assert len(A)==16 and 17 in A
    z=[]
    for d in range(3,8):
        fname=f'{"cap" if d==3 else "recursive"}_axis0_d{d}.txt'
        with (F/'doublecaps'/fname).open() as f:
            for rows in f:
                l,*U=map(int,rows.split())
                if l!=cap:continue
                B=sorted(t for t in A if all((t&u).bit_count()%2==0 for u in U))
                if len(B)==nb:z.append((U,B))
    assert z
    terminals.append(dict(labels=sorted(A),capacity=cap,first_violating_dual_flag=z[0][0],violators=z[0][1]))
assert len(terminals)==3
out=dict(rational_source=h0,binary_source=h1,ordinary_checks=4096,
         full_binary_nonzeros=sum(binR),tucker_ranks=[8]*3,ambient_D961_agreement=True,
         common_denominator_p=p,common_denominator_q=q,max_cleared_degree=degree,
         independent_GF16_samples=degree+1,interpolation_checks=4096*(degree+1),
         core_valuations=orders[32:],max_exterior_pole=-min(orders[:32]),root17_rejected_terminals=terminals)
b=json.dumps(out,indent=2)+'\n'
(root/'verify-D1101-F424-F425-fixed-core-arithmetic.json').write_text(b)
print(sha256(b.encode()).hexdigest());print(b)
