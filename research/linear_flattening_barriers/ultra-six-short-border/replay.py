#!/usr/bin/env python3
"""Modular replay of the small-coefficient and deterministic high-height seeds."""
import hashlib
import itertools
import json
from construction import matrices, rank


def sc(a,t,p):
    return [[x*t % p for x in row] for row in a]


def add(a,b,p):
    return [[(x+y)%p for x,y in zip(u,v)] for u,v in zip(a,b)]


def mm(a,b,p):
    bt=list(zip(*b))
    return [[sum(x*y for x,y in zip(row,col)) % p for col in bt] for row in a]


def ident(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def solve(a,b,p):
    n=len(a)
    out=[u+v for u,v in zip(a,b)]
    for k in range(n):
        pos=next(i for i in range(k,n) if out[i][k] % p)
        out[k],out[pos]=out[pos],out[k]
        inv=pow(out[k][k] % p,-1,p)
        out[k]=[x*inv % p for x in out[k]]
        for i in range(n):
            if i==k:
                continue
            q=out[i][k] % p
            if q:
                out[i]=[(x-q*y)%p for x,y in zip(out[i],out[k])]
    return [row[n:] for row in out]


def blocks(rows):
    return [list(itertools.chain(*row)) for block_row in rows for row in zip(*block_row)]


def output(m,a,b,p):
    d,n=2*m,3*m
    g=add(mm(a,b,p),sc(mm(b,a,p),-1,p),p)
    assert all(not x for row in g[:d] for x in row)
    assert rank([row[d:] for row in g[d:]],p)==m
    z=[[0]*n for _ in range(n)]
    eye=ident(n)
    k=blocks([[z,sc(b,-1,p),a],[b,z,sc(eye,-1,p)],[sc(a,-1,p),eye,z]])
    actual=rank(k,p)
    assert actual==2*n+m
    projected=[]
    for j in range(n):
        rho=rank([[int(i==j),a[i][j],b[i][j]] for i in range(d)],p)
        trial=rank([row for i,row in enumerate(k) if i % n != j],p)
        assert trial==2*n+m-3+rho
        projected.append(trial)
    digest=hashlib.sha256(json.dumps([a,b],separators=(',',':')).encode()).hexdigest()
    return dict(m=m,n=n,prime=p,commutator_rank=m,koszul_matrix_rank=actual,
                coordinate_projection_rank_histogram={v:projected.count(v) for v in set(projected)},
                normalized_slices_sha256=digest)


def exhaustive_rank_one(a,b,p,d):
    n=len(a)
    maps=[ident(n)[:d],a[:d],b[:d]]
    alpha=[(1,x,y) for x in range(p) for y in range(p)] + [(0,1,y) for y in range(p)] + [(0,0,1)]
    for l in alpha:
        k=next(i for i,v in enumerate(l) if v)
        constraints=[]
        for i in range(3):
            if i!=k:
                constraints += add(maps[i],sc(maps[k],-l[i],p),p)
        assert rank(constraints,p)==n
    return len(alpha)


def seed(m,p):
    d,n=2*m,3*m
    D=3*d*n
    ceil_log2=lambda a:(a-1).bit_length()
    d0=D*(3*D)**28
    Lambda=ceil_log2(d*n+1)
    B0=1+max(d0,(n+1)**4)
    mod=p-1
    ss=pow(4*d0,D,mod)
    eta=(ss**2+ss+Lambda*(d0%mod)*ss+(10*n)**6+1)%mod
    ex=1
    result=[]
    for _ in range(3):
        data=[]
        for _ in range(d):
            row=[]
            for _ in range(n):
                row.append(pow(2,eta*ex%mod,p))
                ex=ex*B0%mod
            data.append(row)
        result.append(data)
    c,f0,h0=result
    cl=[row[:d] for row in c]
    c_inverse=solve(cl,ident(d),p)
    cr=solve(cl,[row[d:] for row in c],p)
    def normalize(u):
        left=mm([row[:d] for row in u],c_inverse,p)
        right=add([row[d:] for row in u],sc(mm([row[:d] for row in u],cr,p),-1,p),p)
        return [x+y for x,y in zip(left,right)]
    f,h=normalize(f0),normalize(h0)
    j=[[x for x in big[d:]]+[(-x)%p for x in small[d:]] for big,small in zip(f,h)]
    rhs=add(mm([row[:d] for row in h],f,p),sc(mm([row[:d] for row in f],h,p),-1,p),p)
    v=solve(j,rhs,p)
    return f+v[m:],h+v[:m],d0.bit_length()


if __name__=='__main__':
    data=[]
    for m,p in ((6,7),(8,11),(12,13)):
        a,b=matrices(2*m)
        item=output(m,a,b,p)
        item.update(family='coefficient_two',projective_directions_checked=exhaustive_rank_one(a,b,p,2*m),
                    max_coefficient=max(abs(v) for mat in (a,b) for row in mat for v in row))
        data.append(item)
    for m,p in ((4,1000000007),(8,1000000009),(12,1000000007),(16,1000000009)):
        a,b,e=seed(m,p)
        item=output(m,a,b,p)
        item.update(family='deterministic_seed',seed_base_log_scale=e)
        data.append(item)
    print(json.dumps(data,indent=2,sort_keys=True))
