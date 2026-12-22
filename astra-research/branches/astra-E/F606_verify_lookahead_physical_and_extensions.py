#!/usr/bin/env python3
from pathlib import Path
from itertools import product
from random import Random
from fractions import Fraction as Q
import contextlib,io,json,re
p=Path(__file__).parent
with contextlib.redirect_stdout(io.StringIO()):
 from F593_materialize_stride2_masks import make,D

G=make(1);J=make(0)
assert len(G)==7
from collections import Counter
import math
flags=[tuple(tuple(i for i,v in enumerate(f) if v) for f in r) for r in G]
small=[i for i,t in enumerate(flags) if all(v==(0,) for v in t)]
assert len(small)==1 and all(all(any(v!=0 for v in f) for f in r) for i,r in enumerate(flags) if i!=small[0])
class_ok=[i for i,r in enumerate(J) if all(any(v and d>>k&1==0 for k,v in enumerate(f)) for f,d in zip(r,D))]
assert len(class_ok)==2
def accept(i,j,m,d,s):
    prev=s
    for bit in range(m-1,-1,-1):
        curr=(d>>(2*((i>>bit)&1)+((j>>bit)&1)))&1
        if prev and curr:return False
        prev=curr
    return True
def rec(A,B,m,s):
    n=2**m;h=n//2
    if m==0:return [[A[0][0]*B[0][0]]]
    if m==1:
        return [[sum(A[i][k]*B[k][j] for k in range(n)) if accept(j,i,m,D[2],s) else 0
                 for j in range(n)] for i in range(n)]
    # Fixed physical original index -> algorithm index; involution.
    P=[i^(((i>>(m-2))&1)<<(m-1)) if not s else i for i in range(n)]
    A2=[[A[P[i]][P[j]] for j in range(n)] for i in range(n)]
    B2=[[B[P[i]][P[j]] for j in range(n)] for i in range(n)]
    R=[[0]*n for _ in range(n)]
    for it,r in enumerate(G if not s else J):
        if s and it not in class_ok:continue
        u,v,w=r
        X=[[sum(u[2*i+j]*A2[h*i+a][h*j+b] for i,j in product(range(2),repeat=2)) for b in range(h)] for a in range(h)]
        Y=[[sum(v[2*i+j]*B2[h*i+a][h*j+b] for i,j in product(range(2),repeat=2)) for b in range(h)] for a in range(h)]
        t=int(not s and it==small[0])
        for a,b in product(range(h),repeat=2):
            assert not X[a][b] or accept(a,b,m-1,D[0],t)
            assert not Y[a][b] or accept(a,b,m-1,D[1],t)
        Z=rec(X,Y,m-1,t)
        for i,j in product(range(2),repeat=2):
            c=w[2*j+i]
            if c:
                for a,b in product(range(h),repeat=2):R[h*i+a][h*j+b]+=c*Z[a][b]
    return [[R[P[i]][P[j]] if accept(j,i,m,D[2],s) else 0 for j in range(n)] for i in range(n)]
rng=Random(606);checks=0
for m in range(1,6):
    n=2**m
    for s in (0,1):
        A=[[rng.randrange(-5,6) if accept(i,j,m,D[0],s) else 0 for j in range(n)] for i in range(n)]
        B=[[rng.randrange(-5,6) if accept(i,j,m,D[1],s) else 0 for j in range(n)] for i in range(n)]
        R=rec(A,B,m,s)
        for i,j in product(range(n),repeat=2):
            assert R[i][j]==(sum(A[i][k]*B[k][j] for k in range(n)) if accept(j,i,m,D[2],s) else 0)
            checks+=1

# Extending the exact lower to all original-q ordinary local stencils and all old stride2 packets.
def add(x,y):return(x[0]+y[0],x[1]+y[1])
def mul(x,y):return(x[0]*y[0]+11*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def sub(x,y):return(x[0]-y[0],x[1]-y[1])
def nn(x):
    a,b=x
    if a>=0 and b>=0:return True
    if a<0 and b<=0:return False
    return a*a>=11*b*b if a>=0 else 11*b*b>=a*a
w0,w1,w2,w3=(8,0),(0,2),(-2,2),(-24,8)
w=[(w0,w1,w2,w3)[q.bit_count()] for q in range(8)]
lam=(3,1)
R=[7,6,6,4,6,4,4,2]
strict={}
for q in range(8):
    flags=[f for f in range(8) if not f&q]
    budgets=[([i for i,f in enumerate(flags) if not f&t],R[q|t]) for t in flags]
    ans=[];target=mul(lam,w[q])
    def dfs(acc,cost):
        i=len(acc)
        if any(sum(acc[j] if j<i else R[q] for j in js)<lb for js,lb in budgets):return
        if i==len(flags):ans.append(tuple(acc));return
        for n in range(R[q]+1):
            t=add(cost,mul((n,0),w[flags[i]]))
            if nn(sub(t,target)):break
            dfs(acc+[n],t)
    dfs([],(0,0))
    assert ans==([(4,0,0,2)] if q.bit_count()==1 else [])
    strict[q]=ans
    # F590 excludes that exact histogram by combining its two doubly flagged terms.
m2={}
for ln in (p/'F606_STRIDE2_AT_LOOKAHEAD_PRICE_EXACT.txt').read_text().splitlines():
    z=re.fullmatch(r'q (\d+) count (\d+) cache \d+ improvements 0 best (-?\d+),(-?\d+) equal 0 threshold (-?\d+),(-?\d+)',ln)
    if z:
        q,n,a,b,x,y=map(int,z.groups())
        assert n==24**3*1197 and (x,y)==mul(mul(lam,lam),w[q])
        assert nn((a-x,b-y)) and (a,b)!=(x,y)
        m2[q]=(a,b)
assert len(m2)==8
print(json.dumps({'actual_masked_dense_outputs_verified':checks,
                  'stateA_rank7_singleton_term':[small[0],flags[small[0]]],
                  'phase_transition_matrix':[[6,1],[2,0]],
                  'physical_gauge':[[list(map(str,f)) for f in r] for r in G],
                  'one_level_arbitrary_stencil_strict_histograms_from_original_phases':strict,
                  'stride2_full_min_prices_weight_scaled_by_8':m2,
                  'optimized_exponent':math.log2(3+math.sqrt(11))},indent=1))
