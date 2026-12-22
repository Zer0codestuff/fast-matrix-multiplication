from collections import defaultdict, Counter
from itertools import combinations
from math import comb

def vec(*terms):
    res=defaultdict(int)
    for i,c in terms: res[i]+=c
    return dict(res)

def solve(n):
    s=n//2
    gates={}
    target={}
    a=lambda i:i
    b=lambda i:s+i
    def add(key,p,u=None,h=None):
        assert key not in gates
        u,h=u or {},h or {}
        left=[(0,p,1)]+[(1,i,c) for i,c in u.items()]+[(2,i,c) for i,c in h.items()]
        right=[(0,p,1)]+[(1,i,-c) for i,c in u.items()]+[(2,i,c) for i,c in h.items()]
        gates[key]={(k,x,y):sum(c*d for i,u,c in left for j,v,d in right
                                if (i+j,u,v)==(k,x,y))
                    for k,x,y in {(i+j,u,v) for i,u,c in left for j,v,d in right}}
    def M(i,j=-1): return ("m",i,j)
    def S(i,j): return ("s",i,j)
    def D(i,j): return ((1,M(i,j)),(-1,M(i)))
    def Q(i,j): return ((1,M(i)),(-1,M(i,i)),(-1,M(i,j)),(1,S(i,j)))
    for i in range(s):
        add(M(i),a(i))
        for j in range(s):
            add(M(i,j),a(i),vec((b(j),1)),vec((b(j),int(i<j))))
            target[a(i),b(j)]=[(2,-c,g) for c,g in D(i,j)]
    for i,j in combinations(range(s),2):
        add(S(i,j),a(i),vec((b(i),1),(b(j),1),(a(j),1)),vec((b(i),1),(b(j),2)))
        add(S(j,i),a(j),vec((b(i),1),(b(j),1),(a(i),-1)),vec((b(i),-1),(b(j),-1)))
        target[a(i),a(j)]=[(2,-c,g) for c,g in Q(i,j)]
        target[b(i),b(j)]=(
            [(0,c,g) for c,g in Q(i,j)]+[(0,-c,g) for c,g in Q(j,i)]
           +[(2,-1,M(i)),(2,1,M(j))]
           +[(2,k*c,g) for k,d in ((1,D(j,i)),(2,D(j,j)),(-1,D(i,i)),(-1,D(i,j))) for c,g in d])
    if n%2==1:
        p=n-1
        add(("p",),p)
        for x in range(n-1):
            add(("x",x),p,vec((x,1)))
            target[x,p]=[(2,1,("x",x)),(2,-1,("p",))]
    assert len(gates)==(n*n+1)//2
    assert set(target)==set(combinations(range(n),2))
    checks=0
    for (i,j),terms in target.items():
        coefficients=defaultdict(int)
        for shift,c,g in terms:
            for (k,x,y),v in gates[g].items(): coefficients[k+shift,x,y]+=c*v
        for k in range(4):
            for x in range(n):
                for y in range(n):
                    want=(int((x,y)==(i,j))-int((x,y)==(j,i))) if k==3 else 0
                    assert coefficients[k,x,y]==want,(n,i,j,k,x,y,coefficients[k,x,y],want)
                    checks+=1
        assert all(k<=6 for k,x,y in coefficients)
    return len(gates),checks

def blocks(n):
    edges=list(combinations(range(n),2))
    labels=defaultdict(list)
    for edge in edges:
        for i in range(n): labels[tuple(sorted((*edge,i)))].append((edge,i))
    counts=Counter()
    for multiset,items in labels.items():
        r=len(items)
        B=[[0]*r for _ in range(r)]
        pos={xy:i for i,xy in enumerate(items)}
        for j,((a,b),c) in enumerate(items):
            for x,y,z,sign in ((a,c,b,1),(b,c,a,-1)):
                if x!=y:
                    B[pos[(tuple(sorted((x,y))),z)]][j]+=sign if x<y else -sign
        if r==1:
            assert abs(B[0][0])==1
        else:
            assert r==3
            det=sum(B[0][i]*(B[1][(i+1)%3]*B[2][(i+2)%3]-
                             B[1][(i+2)%3]*B[2][(i+1)%3]) for i in range(3))
            assert abs(det)==2
        counts[r]+=1
    assert counts=={1:2*comb(n,2),**({3:comb(n,3)} if n>=3 else {})}
    return sum(counts.values())

total=0
for n in range(2,23):
    r,checks=solve(n)
    total+=checks
    print(n,r,checks,blocks(n))
print("total prefix coefficients",total)
