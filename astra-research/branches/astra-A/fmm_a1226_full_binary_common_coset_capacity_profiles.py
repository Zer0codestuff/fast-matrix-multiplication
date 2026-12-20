"""Enumerate common-coset rank-one fibers in F2 with a rank-two difference."""
import itertools,collections,json,math
from pathlib import Path
from flint import nmod_mat
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
F=json.load(open('FMM-A1176-binary-rank2-quotient-occupation.json'))
T=json.load(open('FMM-A1177-common-coefficient-cut-intersections.json'))
d,e=15,11;m=(1<<e)-1;n=d*e
def mb(x):return sum(1<<j for j,t in enumerate(x) if int(t)&1)
def bits(b):
    while b:
        h=b&-b;yield h.bit_length()-1;b^=h
def sum_bits(K,b):
    v=0
    for j in bits(b):v^=K[j]
    return v
def pair(u,v):return sum(v<<(e*j)for j in bits(u))
def unpack(x):
    Y0=0;Y1=0
    for j in range(d):
        y=x&m;x>>=e
        if not y:continue
        if not Y1:Y1=y
        elif y!=Y1:return None
        Y0|=1<<j
    return (Y0,Y1)if Y1 else None
def rows(x):
    return [(x>>(e*j))&m for j in range(d)]
def gf2(V):
    B={}
    for i,x in enumerate(V):
        y=1<<i
        while x:
            k=x.bit_length()-1
            if k not in B:B[k]=x,y;break
            u,v=B[k];x^=u;y^=v
    return B
def red(x,B):
    for j in sorted(B,reverse=True):
        if x>>j&1:x^=B[j][0]
    return x
L=list(map(mb,G['lattice_basis']));D=gf2(L)
V=[[mb(q)for q in W]for W in F['quotient_functionals']]
S=[mb(l)for l in zip(*[list(map(int,r))for r in T['S']])]
assert len(gf2(S))==13 and len(D)==23
assert [len(gf2([mb((x&k).bit_count()%2 for k in W)for x in S]))for W in V]==[len(W)for W in V]
Q={}
H=[]
for l in open('FMM-A1176-binary-rank2-raw.txt'):
    z,r=map(int,l.split())
    x=sum_bits(L,z)
    H.append((z,x,r))
    if r!=2:continue
    rs=sorted(set(rows(x))-{0})
    cs=sorted(set(sum(1<<j for j,z0 in enumerate(rows(x))if z0>>i&1)for i in range(e))-{0})
    if len(rs)==2:rs+=[rs[0]^rs[1]]
    if len(cs)==2:cs+=[cs[0]^cs[1]]
    assert len(rs)==len(cs)==3
    for u,v in itertools.product(cs,rs):
        a=pair(u,v);b=a^x
        if not unpack(b):continue
        q=red(a,D)
        if q:Q.setdefault(q,a)
print('distinct common quotient classes with rank-two difference',len(Q),flush=True)
sizes=collections.Counter();covers=collections.defaultdict(collections.Counter);examples={}
def rankbits(V):
    B={}
    for x in V:
        while x:
            k=x.bit_length()-1
            if k not in B:B[k]=x;break
            x^=B[k]
    return len(B)
def capword(z):
    return [mb((z&w).bit_count()%2 for w in K)for K in V]
p0={z:capword(z)for z,_,_ in H};p0[0]=[0]*12
def fsum(x,y):return [a^b for a,b in zip(x,y)]
for q,a in Q.items():
    U=[(0,a)]
    for z,b,r in H:
        f=unpack(a^b)
        if f:U.append((z,a^b))
    sizes[len(U)]+=1
    for i,base in enumerate(U):
        W=U[i+1:];D=[(b,fsum(p0[base[0]],p0[b[0]]))for b in W]
        for k in range(1,len(D)+1):
            for subset in itertools.combinations(D,k):
                mats=[x[0][1]for x in subset]
                cap=sum(rankbits([x[1][h]for x in subset])for h in range(12))
                covers[k+1][cap]+=1
                if cap>k+1:examples.setdefault(k+1,[]).append([q,[list(unpack(x))for x in [base[1],*mats]],cap])
    printit=False
print('sizes',sorted(sizes.items()),flush=True)
for k,f in sorted(covers.items()):
    print('outside',k,'all distinct subsets',sum(f.values()),'maximum',max(f),'survivors',sum(v for q,v in f.items()if q>k),flush=True)
with Path('FMM-A1226-full-binary-common-quotient-capacity.json').open('x')as file:
    json.dump(dict(classes=len(Q),fiber_sizes=sorted(sizes.items()),
                   caps={k:sorted(v.items())for k,v in covers.items()},examples=examples),file,separators=(',',':'));file.write(chr(10))
