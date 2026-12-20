"""Independent support-type coefficient calculation using bitset CSP/DP."""
import collections,itertools,json
from pathlib import Path
C=[0,3,4,6,9,12,15];gap=[0,0,2,3,3,3,3]
# Express 5 possible subspace support types by actual witness coordinate
# support: dimension 2 contains both singletons; oblique means rank one.
typ=[(),(1,),(2,),(3,),(1,2)]
def check(k,a,b):
    if not k:return True
    v=typ[a];w=typ[b]
    possible=all((x&y)&k in (0,3)for x in v for y in w)
    return possible
# All equality patterns: partial matchings on four colors.
match=[(),*((p,)for p in itertools.combinations(range(4),2)),
       *[ ((0,j),tuple(k for k in range(1,4)if k!=j))for j in range(1,4)]]
masks=list(range(25));tr={}
for k in range(4):
    for i in masks:
        a,b=divmod(i,5)
        tr[k,i]=sum(1<<j for j in masks for x,y in [divmod(j,5)]
                      if (i==j if not k else check(k,a,y)and check(k,x,b)))
def ijcode(m,n,r,s):
    e=tuple(sorted((r,s)))
    return int(e not in m)+2*int(e not in n)
D=set();counts=collections.Counter()
def store(M):
    T=[divmod(t,5)for t in M]
    d=sum(len(typ[x])+len(typ[y])for x,y in T)
    if d<6:return
    counts[d]+=1
    P=[(len(typ[x]),len(typ[y]))for x,y in T]
    U=any(1 in typ[x]or 2 in typ[x]for x,y in T)
    W=any(1 in typ[y]or 2 in typ[y]for x,y in T)
    D.add(min((tuple(sorted(P)),U,W),(tuple(sorted((y,x)for x,y in P)),W,U)))
for m,n in itertools.product(match,repeat=2):
    K=[[ijcode(m,n,i,j)for j in range(4)]for i in range(4)]
    def f(A,V):
        if not V:store(A);return
        M,*W=V;i=len(A)
        while M:
            b=M&-M;t=b.bit_length()-1;M^=b
            X=[e&tr[K[i][j],t]for j,e in enumerate(W,i+1)]
            if all(X):f(A+[t],X)
    f([],[(1<<25)-1]*4)
assert dict(counts)=={6:36200,7:8808,8:1130},counts
out=set()
intersections=[]
for U in itertools.product(range(3),repeat=4):
    for W in itertools.product(range(3),repeat=4):
        k=sum(gap[x]for x in U+W)
        if k<=2:intersections.append((U,W,k))
for P,su,sw in D:
    d=sum(x+y for x,y in P)
    for U,W,k in intersections:
        if k>d-6:continue
        L=sum(U);M=sum(W)
        if not L or not M:continue
        R=[];E=[]
        for (u,w),a,b in zip(P,U,W):
            A=L-u;B=M-w
            if a>A or b>B:break
            x=A-a;y=B-b
            t=max(x-C[b],y-C[a],x-A*b,y-B*a)
            R.append(t)
            E.append((y-1-B*(a-1)if a else 1000,x-1-A*(b-1)if b else 1000))
        if len(R)!=4 or sum(R)>-3:continue
        caps=[x-3-sum(R)for x in R]
        if su and all(q[0]>z for q,z in zip(E,caps)):continue
        if sw and all(q[1]>z for q,z in zip(E,caps)):continue
        out.add((P,U,W))
expected={(tuple(tuple(z)for z in q['deficits']),tuple(q['intersection_u']),tuple(q['intersection_w']))
          for q in json.load(open('FMM-A910-two-uncolored-support-prices.json'))['survivors']}
assert out==expected and len(out)==7, (len(out),len(expected),out-expected,expected-out)
for P,U,W in sorted(out):print(P,U,W)
with Path('FMM-A911-independent-two-uncolored-certificate.json').open('x')as f:
    json.dump(dict(raw_deficit_counts=counts,shapes=sorted(out)),f,indent=2);f.write('\n')
