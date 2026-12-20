"""Independent min-plus occupancy replay for generic three-atom bridges."""
import collections,itertools,json
from pathlib import Path
C=[0,3,4,6,9,12,15];gap=[0,0,2,3,3,3,3]
x=set()
for k in range(16):
    v=tuple((k>>i)&1 for i in range(4))
    x.add(v+(0,)*4);x.add((0,)*4+v)
for i in range(4):
    v=tuple(int(i==j)for j in range(4));x.add(v+v)
S={(0,)*8}
for _ in range(3):S={tuple(a+b for a,b in zip(u,v))for u in S for v in x}
P=set()
for v in S:
    if sum(v)<8:continue
    for z in itertools.product(*(range(a+1)for a in v)):
        if sum(z)<8:continue
        X=tuple(sorted(zip(z[:4],z[4:])));Y=tuple(sorted(zip(z[4:],z[:4])))
        P.add(min(X,Y))
def I(m):
    return [v for v in itertools.product(range(4),repeat=4)if sum(gap[x]for x in v)<=m]
V=I(4)
Q=collections.Counter()
for A in sorted(P):
    D=sum(x+y for x,y in A)
    for i,j in itertools.product(V,repeat=2):
        G=sum(gap[x]for x in i+j)
        if G>D-8:continue
        for g in range((D-G-8)//4+1):
            for s in range(g+1):
                u=sum(i)+s;w=sum(j)+g-s
                K=[]
                for (p,q),x,y in zip(A,i,j):
                    U=u-p;W=w-q
                    if U<x or W<y:break
                    a=U-x;b=W-y
                    K.append(max(a-C[y],b-C[x],a-U*y,b-W*x))
                if len(K)!=4 or sum(K)>-4:continue
                Q[(D,u,w,sum(K))]+=1
                assert (u,w) in [(4,4),(4,5)]
                assert i==(1,1,1,1)
                assert any(x and y for x,y in A)
                assert sum(bool(x and y)for x,y in A)>=3
                if (u,w)==(4,4):
                    assert j==(1,1,1,1) and K==[-1]*4 and max(max(x)for x in A)<=2
                else:
                    assert sum(y==2 for x,y in A)>=3 and max(x for x,y in A)==1
                    cap=[x-4-sum(K)for x in K]
                    assert max(cap)<=0
                    assert all(w-q-y>=2 or (w-q-y==1 and h<=-1)for (p,q),y,h in zip(A,j,cap))
expected=collections.Counter()
for e in json.load(open('FMM-A915-three-uncolored-generic-profiles.json'))['survivors']:
    E=e['example'];expected[(sum(x+y for x,y in E['deficits']),*E['dims'],E['total_delta'])]=e['count']
assert Q==expected and sum(Q.values())==23
print('confirmed exact class counts',dict(sorted(Q.items())))
with Path('FMM-A916-independent-three-uncolored-generic.json').open('x')as f:
    json.dump(dict(classes=[[*k,v]for k,v in sorted(Q.items())],count=sum(Q.values())),f,indent=2);f.write('\n')
