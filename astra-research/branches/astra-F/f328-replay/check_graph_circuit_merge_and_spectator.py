from fractions import Fraction as Q
from itertools import product
import json

def tr(M):return list(map(list,zip(*M)))
def outer(a,b):return [x*y for x in a for y in b]
def zeros(n):return [Q()]*n
def ei(n,k):return [Q(i==k)for i in range(n)]
def sq(v):return sum(x*x for x in v)
def matvec(A,x):return [sum(a*b for a,b in zip(u,x))for u in A]
def solve(A,y=None):
    n=len(A[0])
    x=[list(r)+[v]for r,v in zip(A,y if y is not None else zeros(len(A)))]
    k=0;p=[]
    for j in range(n):
        i=next((i for i in range(k,len(x))if x[i][j]),None)
        if i is None:continue
        x[k],x[i]=x[i],x[k];g=x[k][j];x[k]=[z/g for z in x[k]]
        for i in range(len(x)):
            if i==k:continue
            g=x[i][j]
            if g:x[i]=[a-g*b for a,b in zip(x[i],x[k])]
        p.append(j);k+=1
    assert all(not row[-1] for row in x[k:])
    s=zeros(n)
    for i,j in enumerate(p):s[j]=x[i][-1]
    K=[]
    for j in range(n):
        if j in p:continue
        v=ei(n,j)
        for i,b in enumerate(p):v[b]=-x[i][j]
        K.append(v)
    return s,K,len(p)
def rk(A):return solve(A)[2]
def inv(A):return tr([solve(A,ei(len(A),i))[0]for i in range(len(A))])

def certify(T):
    p=len(T)-1;a=len(T[0][0]);b=len(T[0][1])
    U=tr([u for u,v in T]); V=[v for u,v in T]
    s=[outer(u,v)for u,v in T]
    assert all(any(u)and any(v)for u,v in T)
    assert not any(sum(q)for q in zip(*s))
    assert rk(s)==p and all(rk(s[:j]+s[j+1:])==p for j in range(p+1))
    assert rk(U)==a and rk(V)==b
    return dict(terms=p+1,left_rank=a,right_rank=b,excess=p+1-a-b)

def connected(a,b,E):
    # Tree-split each cycle edge at the row endpoint and collapse only its row.
    leader=list(range(a+b)); aliases=list(range(a));FE=[]
    def f(j):
        while leader[j]!=j:j=leader[j]
        return j
    for i,j in E:
        x,y=f(i),f(a+j)
        if x!=y:
            leader[x]=y;FE.append((i,j,i));continue
        FE.append((len(aliases),j,i));aliases.append(i)
    assert len({f(j)for j in range(a+b)})==1
    T=[]
    for x,old in enumerate(aliases):
        v=zeros(b)
        for i,j,_ in FE:
            if i==x:v[j]-=1
        T.append((ei(a,old),v))
    for j in range(b):
        u=zeros(a)
        for _,k,i in FE:
            if k==j:u[i]+=1
        T.append((u,ei(b,j)))
    assert len(T)==len(E)+1
    certify(T)
    return T

def merge(A,B,s):
    sa,sb=len(A[0][0]),len(A[0][1]);ta,tb=len(B[0][0]),len(B[0][1])
    p=len(A)-1
    assert p+1>sa+sb 
    au,av=A[0];bu,bv=B[0]
    U=tr([u for u,v in A[1:]]);Vt=tr([v for u,v in A[1:]])
    c,CK,_=solve(Vt,[-v for v in av])
    d,DK,_=solve(U,[-u for u in au])
    dot=lambda a,b:sum(x*y for x,y in zip(a,b))
    # Pick d outside im V and a null-covector variation ensuring κ≠0.
    if not any(dot(d,q)for q in CK):
        z=next(z for z in DK if any(dot(z,q)for q in CK));d=[x+y for x,y in zip(d,z)]
    if not 1+dot(c,d):
        z=next(z for z in CK if dot(z,d)); c=[x+y for x,y in zip(c,z)]
    kappa=1+dot(c,d); assert kappa
    assert matvec(U,d)==[-u for u in au] and matvec(Vt,c)==[-v for v in av]
    ss=[(au+[s*x for x in bu],av+[s*y for y in bv])]
    ss.extend((u+[s*c[i]*x for x in bu],v+[s*d[i]*y for y in bv])for i,(u,v)in enumerate(A[1:]))
    ss.extend((zeros(sa)+[s*s*kappa*x for x in u],zeros(sb)+v)for u,v in B[1:])
    meta=certify(ss)
    # After inverse scale, B-only nonanchors are literally unchanged; A
    # nonanchor core rows unchanged and off-block terms vanish at s=0.
    for i,(u,v) in enumerate(A[1:],1):
        uu,vv=ss[i];assert uu[:sa]==u and vv[:sb]==v
    for i,(u,v) in enumerate(B[1:],len(A)):
        uu,vv=ss[i]
        assert [x/(s*s*kappa)for x in uu[sa:]]==u and vv[sb:]==v and not any(uu[:sa]+vv[:sb])
    return ss,meta

def padded_fixture(core_a,core_b,E,isolate_actual,t):
    T=connected(core_a,core_b,E)
    N=len(T); b=core_b;a=N-b
    assert a>core_a
    U=tr([u for u,v in T]);Vt=tr([v for u,v in T]);V=tr(Vt)
    K=solve(Vt)[1]
    for v in K:
        if rk(U+[v])>len(U):U.append(v)
    assert len(U)==a
    L=[solve(Vt,ei(b,j))[0]for j in range(b)]
    W=U+L
    Wi=inv(W)
    assert [r[a:]for r in Wi]==V
    scale=[Q(1,t*t)]*core_a+[Q(1,t)]*(a-core_a)+[Q(1)]*b
    projs=[]
    for j in range(N):
        u=[scale[i]*W[i][j]for i in range(N)]
        v=[Wi[j][k]/scale[k]for k in range(N)]
        projs.append((u,v))
    edge_cols=tr([outer(u,v)for u,v in T])
    defs=[solve(edge_cols,outer(ei(core_a,i),ei(core_b,j)))[0]for i,j in E]
    first=[Q(int(i==j))for i,j in product(range(N),repeat=2)]
    rs=[outer(u,v)for u,v in projs]
    assert [sum(v)for v in zip(*rs)]==first
    ids=list(range(core_a+isolate_actual))+list(range(a,N));D=len(ids)
    assert core_a+isolate_actual<=a
    err=Q()
    for e,(i0,j0) in enumerate(E):
        d=defs[e]
        for i,j in product(ids,repeat=2):
            z=sum(t*t*d[l]*r[i*N+j]for l,r in enumerate(rs))
            r=z-int(i==i0 and j==a+j0)
            err+=r*r
    amp=max(sq([Q(1)]+[t*t*d[l]for d in defs])*sq(u)*sq(v)
            for l,(u,v)in enumerate(projs))
    assert err>0 and err/t**2<N**6 and amp*t**4<N**6
    return dict(physical=D,count=N,padded=N-D,isolates=isolate_actual,error_squared_over_t_squared=float(err/t**2),
                full_atom_squared_times_t_fourth=float(amp*t**4))
cycle=connected(2,2,list(product(range(2),repeat=2)))
edge=connected(1,1,[(0,0)])
thick=connected(2,3,list(product(range(2),range(3))))
X,one=merge(cycle,edge,Q(1,16))
Y,two=merge(thick,cycle,Q(1,16))
Z,three=merge(Y,X,Q(1,32))
assert len(X)==6 and len(Y)==11 and len(Z)==16
padded=[padded_fixture(a,b,list(product(range(a),range(b))),s,Q(1,2**e))
        for a,b,s in ((2,2,1),(2,3,1),(2,3,2),(3,3,1),(3,3,3))for e in (3,6)]
print(json.dumps(dict(status='PASS',merged=[one,two,three],padded=padded),indent=2))
