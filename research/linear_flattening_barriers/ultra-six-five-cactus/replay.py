#!/usr/bin/env python3
"""Exact finite-field checks for the five-slice Frobenius-envelope mechanism."""
from collections import defaultdict
import hashlib
import itertools
import json
import math


def rank(rows, p):
    piv = {}
    for row in rows:
        row = {i:x % p for i,x in row.items() if x % p}
        while row:
            j = min(row)
            if j not in piv:
                inv = pow(row[j], -1, p)
                piv[j] = {i:x*inv % p for i,x in row.items()}
                break
            c = row[j]
            for i,x in piv[j].items():
                s = (row.get(i,0)-c*x) % p
                if s:
                    row[i] = s
                elif i in row:
                    del row[i]
    return len(piv)


def mm(a,b,p):
    return [[sum(x*y for x,y in zip(row,col)) % p for col in zip(*b)] for row in a]


def zeros(m,n=None):
    if n is None:
        n=m
    return [[0]*n for _ in range(m)]


def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def prototype(a,p):
    n=4*a
    ds=[eye(a),zeros(a),[[int(i==j)*(i+1) for j in range(a)] for i in range(a)],
        [[1+int(i==j)*(i+1) for j in range(a)] for i in range(a)]]
    i0,o,d1,d2=ds
    ll=[i0+o,o+i0,d1+d2,o+d2]
    xs=[]
    for l in ll:
        x=zeros(n)
        for i in range(2*a):
            for j in range(a):
                x[a+i][j]=l[i][j] % p
                x[3*a+j][a+i]=l[i][j] % p
        xs.append(x)
    beta=zeros(n)
    for i in range(n):
        j=i+3*a if i<a else (i-3*a if i>=3*a else i)
        beta[i][j]=1
    assert rank([dict(enumerate(r)) for r in mm(xs[0],xs[0],p)],p)==a
    for x in xs:
        assert mm(list(zip(*x)),beta,p)==mm(beta,x,p)
    for x,y in itertools.combinations(xs,2):
        assert mm(x,y,p)==mm(y,x,p)
    for x,y,z in itertools.product(xs,repeat=3):
        assert all(not c for row in mm(mm(x,y,p),z,p) for c in row)
    for i in range(1,4):
        equations=[]
        for l in ll[:i]:
            for j,k in itertools.combinations(range(a),2):
                row={}
                for u in range(2*a):
                    row[u*a+k]=l[u][j]
                    row[u*a+j]=-l[u][k]
                equations.append(row)
        assert rank(equations,p)==i*a*(a-1)//2
    return xs,beta


def form_nullity(xs,p):
    n=len(xs[0])
    idx={v:i for i,v in enumerate(itertools.combinations_with_replacement(range(n),2))}
    def index(i,j):
        return idx[(min(i,j),max(i,j))]
    def equations():
        for x in xs:
            for i,j in itertools.combinations(range(n),2):
                row=defaultdict(int)
                for k in range(n):
                    if x[k][i]:
                        row[index(k,j)]+=x[k][i]
                    if x[k][j]:
                        row[index(i,k)]-=x[k][j]
                yield row
    return len(idx)-rank(equations(),p)


def koszul_rank(slices,k,p):
    N=len(slices[0])
    insets=list(itertools.combinations(range(5),k))
    outsets=list(itertools.combinations(range(5),k+1))
    columns={z:t for t,z in enumerate(insets)}
    def rows():
        for out in outsets:
            for i in range(N):
                r={}
                for j,f in enumerate(out):
                    sub=out[:j]+out[j+1:]
                    off=columns[sub]*N
                    sign=(-1)**j
                    for u,val in enumerate(slices[f][i]):
                        if val:
                            r[off+u]=sign*val
                yield r
    return rank(rows(),p)


def all_basis_products(a,xs,beta,p):
    mons=[x for x in itertools.product(range(3),repeat=4) if sum(x)<=2]
    mons.sort(key=lambda t:(sum(t),t))
    ids={x:i for i,x in enumerate(mons)}
    assert len(mons)==15 and mons[0]==(0,0,0,0)
    n=4*a
    size=n+30
    def add_exps(s,t):
        return ids.get(tuple(u+v for u,v in zip(s,t)))
    actions=[]
    for ex in mons:
        act=eye(n)
        for k,r in enumerate(ex):
            for _ in range(r):
                act=mm(act,xs[k],p)
        actions.append(act)
    table=[[{} for _ in range(size)] for _ in range(size)]
    def put(i,j,m):
        table[i][j]=table[j][i]=m
    for i,s in enumerate(mons):
        for j,t in enumerate(mons):
            q=add_exps(s,t)
            if q is not None:
                put(i,j,{q:1})
        for j in range(n):
            put(i,15+j,{15+k:row[j] for k,row in enumerate(actions[i]) if row[j]})
        for j in range(15):
            put(i,15+n+j,{15+n+k:1 for k,t in enumerate(mons) if add_exps(s,t)==j})
    for i,j in itertools.combinations_with_replacement(range(n),2):
        ff={}
        for q,M in enumerate(actions):
            value=sum(M[k][i]*beta[k][j] for k in range(n)) % p
            if value:
                ff[15+n+q]=value
        put(15+i,15+j,ff)
    def product_left(d,z):
        out=defaultdict(int)
        for i,x in d.items():
            for j,y in table[i][z].items():
                out[j]+=x*y
        return {k:x%p for k,x in out.items() if x%p}
    for i,j,k in itertools.product(range(size),repeat=3):
        assert product_left(table[i][j],k)==product_left(table[j][k],i)
    assert all(table[0][i]=={i:1} for i in range(size))
    lam=15+n
    gram=[[t.get(lam,0) for t in row] for row in table]
    assert rank([dict(enumerate(u)) for u in gram],p)==size
    gen=[ids[tuple(int(k==i) for k in range(4))] for i in range(4)]
    slices=[gram]
    for el in gen:
        x=[[table[el][j].get(i,0) for j in range(size)] for i in range(size)]
        assert [row[15:15+n] for row in x[15:15+n]]==xs[gen.index(el)]
        assert mm(list(zip(*x)),gram,p)==mm(gram,x,p)
        slices.append(mm(gram,x,p))
    kr=[koszul_rank(slices,k,p) for k in range(5)]
    assert kr==[size*math.comb(4,k) for k in range(5)]
    checksum=hashlib.sha256(json.dumps(slices,separators=(',',':')).encode()).hexdigest()
    return dict(envelope_size=size, associativity_basis_triples=size**3,
                perfect_gram_rank=size, koszul_ranks=kr, tensor_slice_checksum=checksum)


def run(a,p,full=False):
    xx,bb=prototype(a,p)
    c=form_nullity(xx,p)
    assert c==(a*a+5*a)//2+1
    case=dict(a=a, prime=p, module_size=4*a, form_nullity=c,
              sequential_chart_ranks=[i*a*(a-1)//2 for i in range(1,4)])
    if full:
        case.update(all_basis_products(a,xx,bb,p))
    return case


if __name__=='__main__':
    data=[run(a,p,full) for a,p,full in ((2,101,True),(3,103,True),(4,127,False),(6,1009,False))]
    for a in range(520,1500):
        N=4*a+30
        q=N+a//16
        d=N*N+17*a*a+4*a-1
        assert d>q*(2*N+3)
        delta=a*a-248*a-991
        coeff=8*a+63
        t=(delta+coeff-1)//coeff
        assert d>(N+t-1)*(2*N+3) and d<=(N+t)*(2*N+3)
        assert t>=a//16+1
    print(json.dumps(data,indent=2,sort_keys=True))
