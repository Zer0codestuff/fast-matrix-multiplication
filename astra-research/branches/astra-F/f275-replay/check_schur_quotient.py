#!/usr/bin/env python3
from itertools import product,combinations
import json,random
N=5;degree=4;d=degree-1;p=7
E=[(i,j) for i in range(N) for j in range(N) if i!=j]
L0=[pow(i+1,0,p) for i in range(N)]
rows=[[pow(i+1,k,p) for i in range(N)] for k in range(d+1)]
def plus(a,b,t=1):return [(x+t*y)%p for x,y in zip(a,b)]
def scale(a,t):return [t*x%p for x in a]
def dot(a,b):return sum(x*y for x,y in zip(a,b))%p
def unit(i,n):return [int(i==j) for j in range(n)]
def rem(v,b):
    v=list(v)
    for i in sorted(b):
        if v[i]:v=plus(v,b[i],-v[i])
    return v
def basis(vs):
    b={}
    for v in vs:
        z=rem(v,b)
        i=next((i for i,x in enumerate(z) if x),None)
        if i is not None:b[i]=scale(z,pow(z[i],-1,p))
    return b
def rank(vs):return len(basis(vs))
rng=random.Random(275)

def run(del_edges,extra_H,restrict,cancels):
    N0=len(E)
    Pbasis=([plus(unit(i,N),unit(N-1,N),-1) for i in range(N-1)] if restrict
            else [unit(i,N) for i in range(N)])
    n=len(Pbasis)
    assert all(rank([[v[b] for a,b in E if a==i] for v in Pbasis])==degree for i in range(N))
    hb=basis([unit(i,N0) for i,x in enumerate(E) if x in del_edges]+extra_H)
    h=len(hb)
    tape=[]
    for j,(a,b) in enumerate(E):
        w=rem(unit(j,N0),hb)
        if not any(w):continue
        for lane in (0,1):
            tape.append((unit(a+lane*N,2*N),unit(b+lane*N,2*N),w))
    for k in range(cancels):
        while True:
            l=[rng.randrange(p) for _ in range(2*N)]
            b=[rng.randrange(p) for _ in range(2*N)]
            w=rem([rng.randrange(p) for _ in range(N0)],hb)
            if (dot(l,rows[0]+rows[0]) and any(b) and any(w)):break
        tape.extend([(l,b,w),(l,b,scale(w,-1))])
    assert rank([w for a,b,w in tape])==N0-h
    R=len(tape);Z0=[]
    D=[[dot(a,u+u) for a,b,w in tape] for u in rows]
    assert all(D[0])
    Dp=[dot(a,[0]*N+rows[0]) for a,b,w in tape]
    U=[[dot(b,scale(v,-1)+v) for a,b,w in tape] for v in Pbasis]
    V=[[dot(b,v+[0]*N) for a,b,w in tape] for v in Pbasis]
    assert n-rank(U)<=h//degree
    fs=[[[(u*z)%p for u,z in zip(Di,zv)] for zv in U] for Di in D]
    jb=basis(fs[0]);f=[[rem(v,jb) for v in vv] for vv in fs[1:]]
    gg=[rem([(a*b-c*e)%p for a,b,c,e in zip(Dp,u,D[0],v)],jb) for u,v in zip(U,V)]
    assert all(not any(rem([sum(x*w[k] for x,(a,b,w) in zip(v,tape))%p for k in range(N0)],hb))
               for v in gg+[z for row in f for z in row])
    sr=lambda blocks: sum(blocks,[])
    zero=[0]*R
    xc=[sr([f[i][k]]+[scale(gg[k],-1) if j==i else zero for j in range(d)])
        for i,k in product(range(d),range(n))]
    hc=[sr([f[j][k] if a==i else scale(f[i][k],-1) if a==j else zero
           for a in range(d)]) for i,j in combinations(range(d),2) for k in range(n)]
    rL=rank([v for row in f for v in row]);rH=rank(hc)
    rPhi=rank(xc+[zero+v for v in hc])
    leak=d*n-rPhi+rH
    assert 0<=leak<=h
    assert rH>=rL
    assert (R-N0+h-2*n)*degree*(degree-1)+h*(2*degree-1)>=0
    return dict(n=n,h=h,R=R,wrong_bank_kernel=n-rank(U),Phi_rank=rPhi,H_skew_rank=rH,x_projection_kernel=leak)

out=[]
out.append(run({(0,1),(1,3),(3,4)},[],False,0))
out.append(run({(a,2) for a,b in E if b==2}|{(0,3),(1,3)},[],False,0))
out.append(run(set(),[plus(unit(0,len(E)),unit(5,len(E)),3),
                      plus(unit(4,len(E)),unit(12,len(E)),2)],True,6))
assert out[0]['x_projection_kernel']>0
assert out[1]['wrong_bank_kernel']>0
print(json.dumps(dict(status='PASS',data_prime=p,graph_degree=degree,fixtures=out),indent=2))
