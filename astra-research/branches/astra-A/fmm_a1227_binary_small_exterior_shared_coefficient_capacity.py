"""Exact shared coefficient test for the few F2 one-quotient survivors with 2 or 3 outside terms."""
import itertools,collections,json
from pathlib import Path
F=json.load(open('FMM-A1226-full-binary-common-quotient-capacity.json'))
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
Q=json.load(open('FMM-A1176-binary-rank2-quotient-occupation.json'))
A=json.load(open('FMM-A1177-common-coefficient-cut-intersections.json'))
def mb(V):return sum(1<<j for j,t in enumerate(V)if int(t)&1)
def bits(b):
    while b:
        x=b&-b;yield x.bit_length()-1;b^=x
def gf2(V):
    R={}
    for i,x in enumerate(V):
        y=1<<i
        while x:
            k=x.bit_length()-1
            if k not in R:R[k]=x,y;break
            u,v=R[k];x^=u;y^=v
    return R
def coef(z,R):
    y=0
    while z:
        a,b=R[z.bit_length()-1];z^=a;y^=b
    return y
def pair(u,v):return sum(v<<(11*j)for j in bits(u))
def dot(M,z):return mb((p&z).bit_count()%2 for p in M)
R=gf2(map(mb,G['lattice_basis']))
P=[list(map(mb,W))for W in Q['quotient_functionals']]
S=[mb(r)for r in zip(*A['S'])]
N=[mb(dot(S,v) for v in [])] if False else None
W=[[mb((z&a).bit_count()%2 for z in S)for a in M]for M in P]
assert all(len(gf2(U))==len(P0)for U,P0 in zip(W,P))
def basis(seq):return [seq[j]for j in gf2(seq).keys()] if False else [u for j,u in sorted((p[1].bit_length()-1,seq[p[1].bit_length()-1])for p in gf2(seq).values())]
out=[]
for k,vs in F['examples'].items():
    assert int(k) in (2,3)
    for i,(q,ext,_) in enumerate(vs):
        v=[pair(*a)for a in ext]
        H=basis([coef(x^v[0],R)for x in v[1:]])
        assert len(H)<=int(k)-1 and len(H)>0
        # For each cut, compute coordinates in H* and corresponding row on S*.
        U=[]
        seen=collections.defaultdict(set)
        for M,T in zip(P,W):
            A0=[mb((v&z).bit_count()%2 for v in H)for z in M]
            D={}
            for q in range(1,1<<len(M)):
                u=w=0
                for j in bits(q):u^=A0[j];w^=T[j]
                assert w
                if u:D[u,w]=q;seen[u].add(w)
            U.append(D)
        best=[0,None]
        def test(C):
            d=[len(gf2([k for (a0,u),k in D.items()if C.get(a0)==u])) for D in U]
            z=sum(d)
            if z>best[0]:best[:]=z,C
        for a0,V in seen.items():
            for v in V:test({a0:v})
        if len(H)==2:
            for a0,b in itertools.combinations(seen,2):
                for v,w in itertools.product(seen[a0],seen[b]):test({a0:v,b:w,a0^b:v^w})
        out.append(dict(outside=int(k),label=i,max_paid=best[0],needed=int(k)+1,attained=best[1]))
cnt=collections.Counter((o['outside'],o['max_paid'])for o in out)
print(sorted(cnt.items()),flush=True)
with Path('FMM-A1227-binary-small-exterior-shared-coefficient-capacity.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
