"""Finite exact fixtures for D691/D692; not a replay of the condenser theorem."""
from itertools import combinations_with_replacement
from math import gcd
import random,json

P=0b10011
def mul(a,b):
    v=0
    while b:
        if b&1:v^=a
        a<<=1
        if a&16:a^=P
        b>>=1
    return v
M=[[mul(a,b) for b in range(16)] for a in range(16)]
I=[0]+[z.index(1) for z in M[1:]]

def chi(r,x):return 1-2*((r&x).bit_count()%2)
ell=7
p=1<<ell
rng=random.Random(96817)
T=[1<<i for i in range(ell)]
for _ in range(40):
    i,j=rng.sample(range(ell),2)
    T[i]^=T[j]
def mapx(x):
    v=0
    for i in range(ell):
        if x>>i&1:v^=T[i]
    return v
assert len({mapx(x) for x in range(p)})==p
S=[mapx(s) for s in range(p) if s.bit_count()<=2 and s]
h=mapx(p-1)
assert all(h!=a^b^c for a,b,c in combinations_with_replacement([0]+S,3))
F=[[int(chi(s,x)==-1) for s in S] for x in range(p)]
assert not any(F[0]) and all(any(y) for y in F[1:])
# Coefficients in a multi-affine anchor+feature product can select a constant.
FF=[[1]+row for row in F]
moment=0
for a,b,c in combinations_with_replacement(range(len(S)+1),3):
    assert sum(chi(h,x)*FF[x][a]*FF[x][b]*FF[x][c] for x in range(p))==0
    moment+=1

k=6
data_words=(len(S)+3)//4
length=data_words+k
assert length<=16
# K=GF(2) matrix entries, eventually applied as ordinary small integer sums.
def enc(col):
    vec=list(col)+[0]*(4*data_words-len(col))
    v=[sum(vec[4*j+i]<<i for i in range(4)) for j in range(data_words)]
    out=[]
    for z in range(length):
        r=0
        for a,w in enumerate(v):
            L=1
            for b in range(data_words):
                if a!=b:L=M[L][M[z^b][I[a^b]]]
            r^=M[L][w]
        out.extend((r>>t)&1 for t in range(4))
    return out
E=[enc([int(i==j) for i in range(len(S))]) for j in range(len(S))]
G=[[sum(a*row[j] for a,row in zip(v,E)) for j in range(4*length)] for v in F]

def rank(X,q=101):
    B={}
    for v in X:
        v=[x%q for x in v]
        for j in range(len(v)):
            z=v[j]
            if z==0:continue
            if j in B:v=[(a-z*b)%q for a,b in zip(v,B[j])]
            else:B[j]=[(a*pow(z,-1,q))%q for a in v];break
    return len(B)
for _ in range(1000):
    J=rng.sample(range(1,p),k)
    rem=set(rng.sample(range(4*length),k))
    assert rank([F[j] for j in J])==k
    assert rank([[x for i,x in enumerate(G[j]) if i not in rem] for j in J])==k
encoded_moment=0
GG=[[1]+v for v in G]
for a,b,c in combinations_with_replacement(range(len(GG[0])),3):
    assert sum(chi(h,x)*GG[x][a]*GG[x][b]*GG[x][c] for x in range(p))==0
    encoded_moment+=1
print(json.dumps(dict(node_bits=ell,Walsh_features=len(S),integer_encoded_features=len(G[0]),
raw_signed_cubic_equations=moment,encoded_signed_cubic_equations=encoded_moment,
exact_rank_after_arbitrary_selected_erasures=1000,max_encoded_integer_value=max(map(max,G)),
note="The frequency set is an invertibly scrambled small exact fixture, not a reconstruction of the GUV condenser."),indent=2))
