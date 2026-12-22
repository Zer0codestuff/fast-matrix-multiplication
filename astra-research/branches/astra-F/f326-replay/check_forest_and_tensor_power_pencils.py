from fractions import Fraction as Q
from itertools import product,combinations
import json

def ei(D,j):return [Q(int(i==j)) for i in range(D)]
def sq(v):return sum(x*x for x in v)
def outer(v,w):return [a*b for a in v for b in w]
def mat_unit(D,i,j):return outer(ei(D,i),ei(D,j))
def plus(a,b):return [x+y for x,y in zip(a,b)]
def test_reconstruct(T,target):
    for k,Y in enumerate(target):
        for ij,z in enumerate(Y):
            i,j=divmod(ij,len(T[0][1]))
            assert sum(a[k]*b[i]*c[j]for a,b,c in T)==z
    return sum(map(len,target))

def fixture(r,c,E,t):
    D=r+c;E=[(a,r+b)for a,b in E];q=len(E)
    # Max matching independently, with exact finite search.
    M=max((s for k in range(q+1)for s in combinations(range(q),k)if
           len({E[i][0]for i in s})==k==len({E[i][1]for i in s})),key=len)
    # For every edge, forest cut potential gives its isolated gradient.
    p=[]
    for a,b in E:
        S={b}
        while True:
            new=S|{x for x,y in E if (x,y)!=(a,b) and y in S}|{y for x,y in E if (x,y)!=(a,b)and x in S}
            if new==S:break
            S=new
        assert a not in S
        pot=[int(x in S)for x in range(D)]
        assert [pot[y]-pot[x]for x,y in E]==[int((x,y)==(a,b))for x,y in E]
        p.append(pot)
    T=[]
    for l in range(D):
        v=ei(D,l);w=ei(D,l)
        for a,b in E:
            if b==l:v[a]+=1/t
            if a==l:w[b]-=1/t
        a=[Q(1)]+[t*d[l]for d in p]
        T.append((a,v,w))
    I=[Q(int(i==j))for i,j in product(range(D),repeat=2)]
    target=[I]+[plus(mat_unit(D,a,b),[t*p[k][i]*intval for i in range(D)for intval in ei(D,i)])
                 for k,(a,b) in enumerate(E)]
    ca=test_reconstruct(T,target)
    assert max(sq(a)*sq(b)*sq(c0)for a,b,c0 in T)*t*t < (2*D)**4
    T=[]
    V=set()
    for e in M:
        a,b=E[e];V.update([a,b])
        for z in (-1,1):
            u,v=ei(D,a),[Q(0)]*D
            u[b]=z*t;v[a]=Q(1,2);v[b]=Q(z,2)/t
            p0=ei(q+1,0);p0[e+1]=z*t
            T.append((p0,u,v))
    for j in range(D):
        if j not in V:T.append((ei(q+1,0),ei(D,j),ei(D,j)))
    for k,(a,b) in enumerate(E):
        if k not in M:T.append((ei(q+1,k+1),ei(D,a),ei(D,b)))
    target=[I]+[plus(mat_unit(D,a,b),[(t*t*x if k in M else 0)for x in mat_unit(D,b,a)])
                for k,(a,b) in enumerate(E)]
    cb=test_reconstruct(T,target)
    assert len(T)==D+q-len(M) and max(sq(a)*sq(b)*sq(c0)for a,b,c0 in T)*t*t<(2*D)**4
    return dict(D=D,edges=q,matching=len(M),shear_count=D,matching_count=len(T),exact_count=D+q,
                exact_coefficients=ca+cb)

def tensor_probe(d,h):
    cells=list(product(range(d),repeat=h));D=len(cells)
    S=list(product((0,1),repeat=h))
    supp=lambda q:{(a,tuple(i+j for i,j in zip(a,q)))for a in cells if all(i+j<d for i,j in zip(a,q))}
    lists=[supp(q)for q in S]
    assert len(set.union(*lists))==sum(map(len,lists))
    bottom=(0,)*h;top=(d-1,)*h
    v=top
    for j in range(h):
        for _ in range(d-1):
            vv=list(v);vv[j]-=1;v=tuple(vv)
    assert v==bottom
    # Propagate a positive current on every nonzero-class edge (decreases total degree).
    f={v:1 for v in cells};steps=0
    while f:
        cc={}
        for U in lists[1:]:
            for a,b in U:
                if b in f:cc[a]=cc.get(a,0)+f[b]
        f=cc;steps+=1
    assert steps==h*(d-1)+1
    return dict(d=d,h=h,D=D,slices=len(S),nilpotence_index=steps,disjoint_support_entries=sum(map(len,lists)))

F=[
 (3,3,[(0,0),(1,1),(2,2)]), # matching
 (1,4,[(0,j)for j in range(4)]), # star
 (3,3,[(0,0),(1,0),(1,1),(2,1),(2,2)]), # path
 (4,3,[(0,0),(0,1),(1,1),(2,2)]), # two trees + isolate
 (3,5,[(0,0),(0,1),(1,1),(1,2),(1,3),(2,3),(2,4)]), # tree
]
out=[fixture(r,c,E,Q(1,2**p))for r,c,E in F for p in (4,7)]
tower=[tensor_probe(d,h)for d,h in ((2,2),(2,3),(2,4),(3,2),(3,3),(4,2))]
print(json.dumps(dict(status='PASS',forest_fixtures=out,total_exact_coefficients=sum(x['exact_coefficients']for x in out),
                      tensor_power_support_fixture=tower),indent=2))
