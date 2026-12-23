import itertools as I, math, json
from fractions import Fraction as F

lamb=[1]*9+[-1,-8]
unit=[1]*11
w=[8,8,0,0,0,0,0,0,0,-8,3]
def pairing(a,b):return sum(u*x*y for u,x,y in zip(lamb,a,b))
assert pairing(w,w)==-8 and pairing(w,unit)==0
def yrows(n,total,squares):
    if n==0:
        if total==0 and squares==0:yield ()
        return
    if n*squares<total**2:return
    q=math.isqrt(squares)
    for x in range(-q,q+1):
        for v in yrows(n-1,total-x,squares-x*x):yield (x,)+v

roots=[]
for s in range(-5,6):
    for d in range(-2,3):
        if (s+d)%2:continue
        a,b=(s+d)//2,(s-d)//2
        k=2+2*a*b
        if k<0:continue
        for y in yrows(7,-2*s,k):
            x=(a,b)+y+(-s,0)
            assert pairing(unit,x)==pairing(w,x)==0 and pairing(x,x)==2
            roots.append(x)
assert len(roots)==len(set(roots))==240
pos={x for x in roots if next(v for v in x if v)>0}
simple=sorted(a for a in pos if all(tuple(x-y for x,y in zip(a,b)) not in pos for b in pos))
assert len(simple)==8
G=[[pairing(a,b) for a in simple] for b in simple]
def det(A):
    a=[[F(x) for x in r] for r in A];o=F(1)
    for i in range(len(a)):
        k=next((k for k in range(i,len(a)) if a[k][i]),None)
        if k is None:return 0
        if k!=i:a[k],a[i]=a[i],a[k];o=-o
        c=a[i][i];o*=c
        a[i]=[x/c for x in a[i]]
        for k in range(i+1,len(a)):
            c=a[k][i];a[k]=[x-c*y for x,y in zip(a[k],a[i])]
    return o
assert det([x[:8] for x in simple]) in (-1,1)
E=[{j for j in range(8) if i!=j and G[i][j]==-1} for i in range(8)]
assert all(G[i][i]==2 and all(G[i][j] in (0,-1) for j in range(8) if j!=i) for i in range(8))
c,=[i for i in range(8) if len(E[i])==3]
arms=[]
for k in E[c]:
    n=1;p=c
    while len(E[k])==2:
        j,=E[k]-{p};p,k=k,j;n+=1
    arms.append(n)
assert sorted(arms)==[1,2,4] and det(G)==1
z=[1]+[0]*10;v=list(zip(unit,*simple,z));deg=[0]+[1]*8+[2]
def prefix(k):
    cnt=0
    for tup in I.product(range(10),repeat=k):
        d=sum(deg[i] for i in tup)
        val=sum(l*math.prod(row[j] for j in tup) for l,row in zip(lamb,v))
        if d<2:assert val==0
        if d==2:
            q=[x for x in tup if x]
            target=1 if len(q)==1 else G[q[0]-1][q[1]-1]
            assert val==target
        cnt+=3
    return cnt
print(json.dumps(dict(width=11,order=2,roots=len(roots),simple_basis=simple,gram=G,prefix_checks=[prefix(3),prefix(4)]),sort_keys=True,indent=2))
