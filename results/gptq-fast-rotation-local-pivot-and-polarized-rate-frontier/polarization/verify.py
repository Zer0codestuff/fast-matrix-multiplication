#!/usr/bin/env python3
from fractions import Fraction as Q
import json
from random import Random
M=1<<30
GRID=16
W=64*GRID
def rounded_mass(a):
    s=0;last=0;result=[]
    for i,wi in enumerate(a):
        s+=wi
        now=s//M
        if now>last:result.append((i,now-last))
        last=now
    assert s==M*M and last==M
    return result
def step(law):
    a=[0]*(W+1);h=[0]*(W+1)
    for p,(x,wx) in enumerate(law):
        aa=(2*x+1)//2
        w=wx*wx
        a[aa]+=w;h[x]+=w
        for q in range(p+1,len(law)):
            y,wy=law[q]
            w=2*wx*wy
            a[(x+y+1)//2]+=w
            h[(2*x*y+x+y-1)//(x+y)]+=w
    return rounded_mass(a),rounded_mass(h)
laws=[[(GRID,M//2),(W,M//2)]]
levels=[]
for d in range(1,10):
    new=[]
    for law in laws:
        X,Y=step(law)
        new.extend((X,Y))
    laws=new
    u=sum(x*w for law in laws for x,w in law)
    den=M*(1<<d)*GRID
    levels.append({"depth":d,"numerator":u,"denominator":den,"support":sum(map(len,laws))})
assert (u,den)==(108789780070304,8796093022208)
assert Q(u,den)<Q(62,5)
# Exact lower bound by right Darboux sum of the decreasing Haar profile.
N=4096
HG=1<<16
def eval_tick(k,x):
    return 2*(N-k)*x*x+(2*k-N)*65*x*HG-128*k*HG*HG
root_ticks=[]
for k in range(1,N+1):
    lo,hi=0,64*HG+1
    assert eval_tick(k,lo)<0 and eval_tick(k,hi)>0
    while hi-lo>1:
        mid=(lo+hi)//2
        if eval_tick(k,mid)<=0:lo=mid
        else:hi=mid
    assert eval_tick(k,lo)<=0<eval_tick(k,lo+1)
    root_ticks.append(lo)
sum_ticks=sum(root_ticks)
assert Q(sum_ticks,N*HG)>Q(25,2)
# Literal exact pivot recursion on actual small normalized Walsh matrices.
rng=Random(202612261446)
def walsh(i,j):return (-1)**((i&j).bit_count()%2)
def matrix(x):
    n=len(x)
    return [[sum(Q(walsh(i,k)*walsh(j,k))*x[k] for k in range(n))/n
             for j in range(n)] for i in range(n)]
def pivots(A):
    A=[row[:] for row in A]; n=len(A);out=[]
    for i in range(n):
        p=A[i][i];assert p>0;out.append(p)
        for j in range(i+1,n):
            for k in range(i+1,n):A[j][k]-=A[j][i]*A[i][k]/p
    return out
def rec(x):
    if len(x)==1:return x[:]
    m=len(x)//2
    z=list(zip(x[:m],x[m:]))
    return rec([(u+v)/2 for u,v in z])+rec([2*u*v/(u+v) for u,v in z])
cells=0
for n in [2,4,8,16]:
    for case in range(20):
        x=[Q(rng.randrange(1,64),rng.randrange(1,8)) for _ in range(n)]
        assert pivots(matrix(x))==rec(x)
        cells+=n
print(json.dumps({"schema":"gptq-exact-polarized-mean-v1","integer_upper_levels":levels,"Haar_right_sum_numerator":sum_ticks,"Haar_right_sum_denominator":N*HG,"literal_pivot_cells":cells,"strict_rate_gap_ratio":str(Q(125,124))},indent=2,sort_keys=True))
