#!/usr/bin/env python3
"""Exact proof replay for real masked MM versus even depth-synchronized dyadic schedules."""
from itertools import product
from fractions import Fraction as Q
import contextlib,io,json,random
from pathlib import Path
p=Path(__file__).parent
with contextlib.redirect_stdout(io.StringIO()):
    from F573_verify_cyclic_mixed_scc import STRASSEN,CLASSICAL
data=json.loads((p/'F588_ALL_STRASSEN_GL2_SUPPORTS.json').read_text())
known=[tuple(t) for t in data['principal_marked_rays']]
rays=known+[(1,i+2) for i in range(6)]
D=(int('0001',2),int('0100',2),int('1000',2))
states=(0,1,2,4)
def trace(terms):
    return [tuple(map(tuple,(u,v,tuple(w[2*i+j] for j,i in product(range(2),repeat=2))))) for u,v,w in terms]
def mask(f):return sum((a!=0)<<j for j,a in enumerate(f))
def supports(decomp):return tuple(sorted(tuple(mask(f) for f in r) for r in decomp))
def mm(a,b):return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2)) for i,j in product(range(2),repeat=2))
def inv(m):
    a,b,c,d=m
    assert a*d-b*c
    return tuple(Q(t,a*d-b*c) for t in (d,-b,-c,a))
def realize(cfg):
    Z=[]
    for i,j in cfg:
        v,w=rays[i],rays[j];Z.append((v[0],w[0],v[1],w[1]))
    H=list(map(inv,Z))
    return [tuple(mm(mm(H[q],f),Z[(q+1)%3]) for q,f in enumerate(r)) for r in trace(STRASSEN)]

def state_of(q,row):
    dst=0
    for j in range(3):
        q_now=(q>>(2-j))&1
        good=row[j]&~D[j] if q_now else row[j]
        if good==0:return None
        dst|=int(not (good&~D[j]))<<(2-j)
    return dst
def matrix(template):
    mat=[[0]*4 for _ in states]
    for i,s in enumerate(states):
        for row in template:
            dst=state_of(s,row)
            if dst is not None:
                assert dst in states
                mat[i][states.index(dst)]+=1
    return tuple(map(tuple,mat))
Mat={}
classic=trace(CLASSICAL)
Cm=matrix(supports(classic))
Mat[Cm]=classic
for temp,cfg in data['patterns']:
    rat=realize(cfg)
    tpl=tuple(tuple(r) for r in temp)
    assert supports(rat)==tpl
    mat=matrix(tpl)
    Mat.setdefault(mat,rat)
assert len(Mat)==9
Sm=tuple(map(tuple,((4,1,1,1),(4,0,1,1),(4,1,0,1),(4,1,1,0))))
assert Sm in Mat
cl=Mat[Cm];st=Mat[Sm]

# Verify nonzero unmasked identities and all masked coefficient identities, in exact Q.
checks=0
for decomp in (cl,st):
    for q in states:
        for i,j,k in product(range(4),repeat=3):
            maskok=all(not((q>>(2-p))&1 and D[p]>>idx&1) for p,idx in enumerate((i,j,k)))
            a,b=divmod(i,2);c,d=divmod(j,2);e,f=divmod(k,2)
            assert int(maskok and a==f and b==c and d==e)==sum(u[i]*v[j]*w[k] for u,v,w in decomp)*int(maskok)
            checks+=1

# Exact Q(sqrt6) proof: scalar pair (a,b) denotes a+b sqrt6.
z=lambda i:(Q(i),Q(0))
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def mul(x,y):return (x[0]*y[0]+6*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def sub(x,y):return (x[0]-y[0],x[1]-y[1])
def nn(x):
    a,b=x
    if a>=0 and b>=0:return True
    if a<0 and b<=0:return False
    if a>=0:return a*a>=6*b*b
    return 6*b*b>=a*a
def dot(a,v):
    y=z(0)
    for k,t in zip(a,v):y=add(y,mul(z(k),t))
    return y
w=(z(1),*((Q(0),Q(1,3)),)*3)
lam=(Q(4),Q(1))
for m in Mat:
    for i,row in enumerate(m):
        assert nn(sub(dot(row,w),mul(lam,w[i])))
assert dot(Sm[0],w)==mul(lam,w[0])
for i in range(1,4): assert dot(Cm[i],w)==mul(lam,w[i])

# Blind schedules: all other matrices >= S on symmetric vectors (u,v,v,v), u>=v>=0.
for m in Mat:
    if m in (Cm,Sm):continue
    for a,b in zip(m,Sm):
        assert a[0]>=b[0] and sum(a)>=sum(b)
for mat in (Cm,Sm):
    assert mat[0][0]+sum(mat[0][1:])>=mat[1][0]+sum(mat[1][1:])
    assert len({(row[0],sum(row[1:])) for row in mat[1:]})==1
def rc(r): return (2*r+6)/(2*r+4)
def rs(r): return (4*r+3)/(4*r+2)
assert rc(Q(4,3))==Q(13,10) and rc(Q(1))==Q(4,3)
assert rs(Q(4,3))==Q(25,22) and rs(Q(1))==Q(7,6)
assert rc(Q(4,3))>rs(Q(1))

# Recursively multiply actual masked dense integer matrices with the selected stencil.
def accepted(i,j,m,d,s):
    prev=s
    for sh in range(m-1,-1,-1):
        curr=(d>>(2*((i>>sh)&1)+((j>>sh)&1)))&1
        if prev and curr:return False
        prev=curr
    return True
def rec(A,B,m,q):
    if m==0:return [[A[0][0]*B[0][0]]]
    n=2**m;h=n//2
    R=[[0]*n for _ in range(n)]
    decomp=st if q==0 else cl
    for u,v,w_ in decomp:
        dst=state_of(q,(mask(u),mask(v),mask(w_)))
        if dst is None:continue
        X=[[sum(u[2*i+j]*A[i*h+a][j*h+b] for i,j in product(range(2),repeat=2)) for b in range(h)] for a in range(h)]
        Y=[[sum(v[2*i+j]*B[i*h+a][j*h+b] for i,j in product(range(2),repeat=2)) for b in range(h)] for a in range(h)]
        Z=rec(X,Y,m-1,dst)
        for i,j in product(range(2),repeat=2):
            c=w_[2*j+i]
            if c:
                for a,b in product(range(h),repeat=2):R[i*h+a][j*h+b]+=c*Z[a][b]
    for i,j in product(range(n),repeat=2):
        if not accepted(j,i,m,D[2],q&1):R[i][j]=0
    return R
rng=random.Random(589)
checks_dense=0
for m in range(1,5):
    n=2**m
    for q in states:
        A=[[rng.randrange(-3,4) if accepted(i,j,m,D[0],q>>2) else 0 for j in range(n)] for i in range(n)]
        B=[[rng.randrange(-3,4) if accepted(i,j,m,D[1],q>>1&1) else 0 for j in range(n)] for i in range(n)]
        R=rec(A,B,m,q)
        for i,j in product(range(n),repeat=2):
            want=sum(A[i][k]*B[k][j] for k in range(n)) if accepted(j,i,m,D[2],q&1) else 0
            assert R[i][j]==want,(m,q,i,j)
            checks_dense+=1
# Exact trigger nonredundancy and complete presence along each physical index axis.
types=[]
for i,k,j in product(range(2),repeat=3):
    sig=(1<<(2*i+k),1<<(2*k+j),1<<(2*j+i))
    types.append(((i,k,j),tuple(z for z in range(3) if sig[z]&D[z])))
assert {q for _,q in types}=={(),(0,),(1,),(2,)}
good=[t for t,q in types if not q]
assert all({t[k] for t in good}=={0,1} for k in range(3))
print(json.dumps({'projective_support_classes_verified':len(data['patterns']),
                  'live_transition_matrices':len(Mat),'matrix_states':[str(x) for x in states],
                  'scoped_adaptive_base':'4+sqrt(6)','blind_schedule_base':'3+sqrt(13)',
                  'exact_masked_and_unmasked_outer_coefficient_checks':checks,
                  'independent_exact_dense_output_checks':checks_dense,
                  'triple_flags':types,'candidate_supports':supports(st)},indent=2))
