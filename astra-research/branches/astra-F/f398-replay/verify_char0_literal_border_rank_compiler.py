from pathlib import Path
from itertools import product,combinations
from fractions import Fraction
import random,json

P=Path(__file__).parent
import integer_port_minors as sym
data=[
((0,1,2,3,4),(0,2),(1,4),'1',{(1,3):'-t+1'}),
((0,1,2,3,5),(0,1),(3,5),'-1',{(3,2):'t'}),
((0,1,2,4,5),(0,1),(4,5),'1',{(4,2):'t+1'}),
((0,1,3,4,5),(0,1),(3,5),'-1',{(3,4):'-d',(3,0):'-td+t-ad+d'}),
((0,2,3,4,5),(0,2),(4,5),'-1',{(3,0):'t'}),
((1,2,3,4,5),(1,2),(4,5),'-1',{(3,2):'t'}),
(tuple(range(6)),(0,1,3),(2,4,5),'-t',{(2,0):'2t^2+ta+tc-t',(2,1):'-tb+tc+t-c',(4,0):'t^2e+tae-te+t'})
]
for S,R,C,q,M in data:
    D,E=sym.Schur(S,R,C)
    assert sym.fmt(D)==q
    for z,a in M.items():assert sym.fmt(E[z])==a

A=[list(row)+[int(i==5)] for i,row in enumerate(sym.A)]+[[0,0,0,0,0,1,0]]
u=list(sym.u)+[0]
def rr(A,p=0,vars=None,solve=False):
    if not A:return (0,[] if solve else None)
    a=[[x%p if p else Fraction(x) for x in row]for row in A];n=len(a);i=0
    m=len(a[0]) if vars is None else vars;pos=[]
    for j in range(m):
        k=next((k for k in range(i,n) if a[k][j]),None)
        if k is None:continue
        a[k],a[i]=a[i],a[k];x=pow(a[i][j],-1,p) if p else 1/a[i][j]
        a[i]=[(x*y)%p if p else x*y for y in a[i]]
        for k in range(n):
            if k!=i and a[k][j]:
                x=a[k][j];a[k]=[(z-x*y)%p if p else z-x*y for z,y in zip(a[k],a[i])]
        pos.append(j);i+=1
        if i==n:break
    if solve:
        if any(a[k][-1] for k in range(i,n)):return i,None
        z=[0]*m
        for k,j in enumerate(pos):z[j]=a[k][-1]
        return i,z
    return i,None
def rank(A,p=0):return rr(A,p)[0]
def sparse_rat(rows):
    B={}
    for row in rows:
        H={j:Fraction(z) for j,z in enumerate(row)if z}
        while H:
            j=min(H);x=H[j]
            if j not in B:
                B[j]={k:y/x for k,y in H.items()};break
            for k,y in B[j].items():
                v=H.get(k,0)-x*y
                if v:H[k]=v
                else:H.pop(k,None)
    return len(B)

def profile(p):
    best=[8]*(p+1);best[p]=7
    for ds in product(range(p+1),repeat=7):
        S=[i for i in range(7) if ds[i]<p]; delta=7-len(S)
        X=[[ds[i] if i==j else A[i][j] for j in S]for i in S]
        if not any(u[i] for i in S):
            a=delta+rank(X,p);best[p]=min(best[p],a);continue
        i=next(i for i in S if u[i]);T=[j for j in S if j!=i]
        Z=[[(ds[x] if x==y else A[x][y]) -u[x]*A[i][y]-u[y]*A[x][i]+u[x]*u[y]*ds[i] for y in T]for x in T]
        h=[A[i][x]-u[x]*ds[i] for x in T]
        r,sol=rr([row+[x]for row,x in zip(Z,h)],p,len(T),True)
        t=p if sol is None else (ds[i]-sum(x*y for x,y in zip(sol,h)))%p
        a=delta+r+2*(t==p);best[t]=min(best[t],a)
    return best
assert profile(3)==[3,3,4,5]

def square(weights,k,L):
    h=0;a=sum(x*x for x in weights)
    while 4**h-1<a:h+=1
    Q=4**h-1;B=2*sum(weights)+2*Q+2
    roots=[B+x for x in weights]+[2**i for i in range(h) for _ in range(3)]
    target=k*B*B+2*B*L+Q
    return roots,target,Q,B

def create_matrix(roots,T,sol):
    w=[1];constraints=[];support=[]
    def create(*idx):
        assert len(set(idx))==len(idx)
        target=len(w);w.append(-sum(w[i]for i in idx));constraints.append((target,*idx))
        return target
    def copy(x):return create(create(x))
    def number(x):
        if x==0:raise ValueError('zero constructed roots not needed here')
        z=0
        for bit in bin(abs(x))[3:]:
            p=copy(z);q=create(z,p);z=create(q)
            if bit=='1':
                p=copy(0);z=create(create(z,p))
        return copy(z) if x>0 else create(z)
    B=[number(2*x)for x in roots];assert [w[i]for i in B]==[2*x for x in roots]
    links=[];t=2*T;j=0
    while t:
        for _ in range(t%4): links.append((number(2**j),number(-2**j)))
        j+=1;t//=4
    N=len(w)
    assert len(constraints)==N-1
    assert all(v[0]==i+1 and all(x<i+1 for x in v[1:]) and sum(w[x]for x in v)==0 for i,v in enumerate(constraints))
    x=[0]*N
    for i,b in enumerate(B):x[b]=int(sol[i])
    assert sum(x[i]*w[i]**2 for i in range(N))+sum(2*w[a]*w[b]for a,b in links)==4*(sum(roots[i]**2 for i in range(len(roots))if sol[i])-T)
    edge=links+[(i,N+j)for j,v in enumerate(constraints)for i in v]
    assert len(set(sum(([i,j]for i,j in edge),[])))==2*N-1
    return N,edge,x
rng=random.Random(398)
cases=0;boolean_subsets=0;matrix_programs=0;explicit_matrix_rank_checks=0;memberships={'YES':0,'NO':0}
for index in range(66):
    n=rng.randrange(1,6) if index else 1
    orig=[rng.randrange(6) for _ in range(n)] if index else [1]
    L=rng.randrange(sum(orig)+1);weight=orig+[0]*n;k=n
    roots,T,Q,B=square(weight,k,L);sq=[x*x for x in roots]
    yes=any(sum(a)==k and sum(z*w for z,w in zip(a,weight))==L for a in product(range(2),repeat=len(weight)))
    reach=1;cut=(1<<(T+1))-1
    for x in sq:reach=(reach|reach<<x)&cut
    assert bool(reach>>T&1)==yes
    for flags in product(range(2),repeat=len(weight)):
        partial=sum(x*y*y for x,y in zip(flags,roots))
        low=T-partial
        hit=sum(flags)==k and sum(z*w for z,w in zip(flags,weight))==L
        assert (0<=low<=Q)==hit
        boolean_subsets+=1
    chosen=next((a for a in product(range(2),repeat=len(weight)) if sum(a)==k and sum(z*w for z,w in zip(a,weight))==L),None)
    flags=list(chosen or [0]*len(weight))
    low=T-sum(x*y*y for x,y in zip(flags,roots))
    slack=[0]*(len(roots)-len(weight))
    if chosen:
        for j in range(0,len(slack),3):
            y=low%4;slack[j:j+y]=[1]*y;low//=4
        assert low==0
    flags+=slack
    N,E,diag=create_matrix(roots,T,flags);matrix_programs+=1
    if index<9:
        mat=[[0]*(2*N-1)for _ in range(2*N-1)]
        for i,j in E:mat[i][j]=mat[j][i]=1
        for i,x in enumerate(diag):mat[i][i]=x
        assert sparse_rat(mat[N:]+mat[:N])==2*(N-1)+int(not yes)
        explicit_matrix_rank_checks+=1
    cases+=1;memberships['YES' if yes else 'NO']+=1

out=dict(status='PASS',integer_schur_entries=sum(len(x[-1]) for x in data),F3_port_profile=[3,3,4,5],F3_port_states=4**7,square_subset_cases=cases,boolean_item_subsets=boolean_subsets,constructed_unit_pivot_programs=matrix_programs,explicit_rational_rank_checks=explicit_matrix_rank_checks,source_outcomes=memberships)
(P/'result.json').write_text(json.dumps(out,indent=2)+'\\n');print(json.dumps(out))

