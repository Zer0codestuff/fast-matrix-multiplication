"""Constructive exact deletion via one/two rank-one matrix transfers."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import sympy as sp,flint
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--offset',type=int,default=0)
p.add_argument('--limit',type=int,default=50);p.add_argument('--tries',type=int,default=30);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a962_joint_same_axis_group_contacts.py').read_text()
exec(s[s.index("s=Path('fmm_a951"):s.index('E=json.load')])
def small(M):return flint.fmpz_mat([[int(x)for x in r]for r in M]).rank()
def solve(M,b):
    if M.row_join(b).rank()!=M.rank():return None
    x=M.gauss_jordan_solve(b)[0];return x.subs({v:0 for v in x.free_symbols})
def canon(v):
    j=next((x for x in v if x),None)
    return list(v/j)if j is not None else list(v)
def choose_transfers(Q0,t):
    n=Q0.rows
    # First use exact sparse circuits of the fixed-factor columns, found by
    # zeroing d-1 coordinates in the nullspace parametrization.
    d=Q0.cols
    out=[]
    rows=[i for i in range(n)if i!=t]
    R=list(itertools.combinations(rows,d-1));rng.shuffle(R)
    for K in R[:max(50,a.tries*3)]:
        M=Q0[[t]+list(K),:];v=sp.zeros(d,1);v[0]=-1
        if M.det():
            u=Q0*(M.inv()*v)
            out.append(u)
    # Also test simple rational nullspace combinations normalized at t.
    for i in range(d):
        if Q0[t,i]:out.append(-Q0[:,i]/Q0[t,i])
    R=list({tuple(q):q for q in out}.values())
    R.sort(key=lambda q:sum(bool(x)for x in q))
    return R[:a.tries]
def rank_constraint(A,S):
    """Condition rank(A+xS)<=1, where S has rank one: one rational x or all."""
    m,n=A.shape;c=None
    for i,j in itertools.combinations(range(m),2):
        for u,v in itertools.combinations(range(n),2):
            q=A[i,u]*A[j,v]-A[i,v]*A[j,u]
            r=A[i,u]*S[j,v]+S[i,u]*A[j,v]-A[i,v]*S[j,u]-S[i,v]*A[j,u]
            if not r:
                if q:return False
            else:
                x=-q/r
                if c is None:c=x
                elif c!=x:return False
    return c if c is not None else True
def material(T,t,ax,u,v,Q0,s0,x0):
    """Make exact fully factored rank<=18 local representation."""
    if s0 is None:s0=sp.zeros(len(T[0][u]),len(T[0][v]))
    z0=vec(T[t][u])*vec(T[t][v]).T*T[t][3]
    R=[]
    for i,t0 in enumerate(T):
        A=vec(t0[u])*vec(t0[v]).T*t0[3]+Q0[i]*z0+x0[i]*s0
        C=A.columnspace()
        if not C:continue
        if len(C)!=1:return None
        X=C[0];Y=X.gauss_jordan_solve(A)[0]
        M=[None]*3;M[ax]=t0[ax];M[u]=bt(X);M[v]=bt(Y)
        R.append(prim(M))
    return merge(R)
def search(T):
    n=len(T);stats=collections.Counter()
    for ax in range(3):
        if time.monotonic()>deadline:break
        u,v=[k for k in range(3)if k!=ax]
        X=sp.Matrix.hstack(*[vec(t[ax])for t in T]);L=X.nullspace()
        if not L:continue
        B=sp.Matrix.hstack(*L);z=sp.zeros(n,1)
        for t in range(n):
            if time.monotonic()>deadline:break
            if not any(B[t,:]):continue
            bad=[i for i in range(n)if T[i][u]!=T[t][u] and T[i][v]!=T[t][v]]
            # The deleted arm shares both factors with itself; do not constrain it.
            P=B[[t]+bad,:];b=sp.zeros(1+len(bad),1);b[0]=-1
            q0=solve(P,b)
            if q0 is not None:
                Y=material(T,t,ax,u,v,B*q0,None,z)
                assert Y is not None and len(Y)<n
                return Y,dict(axis=ax,slot=t,kind='one-dyad'),stats
            for q in choose_transfers(B,t):
                if time.monotonic()>deadline:break
                J=[i for i in bad if q[i]]
                if not J:continue
                U=sp.Matrix.hstack(vec(T[t][u]),vec(T[J[0]][u]));V=sp.Matrix.hstack(vec(T[t][v]),vec(T[J[0]][v]))
                for i in J[1:]:
                    Q1=inter(U,sp.Matrix.hstack(vec(T[t][u]),vec(T[i][u])))
                    R1=inter(V,sp.Matrix.hstack(vec(T[t][v]),vec(T[i][v])))
                    if len(Q1)<2 or len(R1)<2:U=None;break
                if U is None:continue
                X0=vec(T[t][u])*vec(T[t][v]).T*T[t][3]
                M=[vec(w[u])*vec(w[v]).T*w[3]+q[i]*X0 for i,w in enumerate(T)]
                # Both factors must leave the deleted directions, otherwise
                # any compensation is already a one-dyad transfer.
                W1=[U[:,1]+c*U[:,0]for c in [0,1,-1,2,-2,Q(1,2),Q(-1,2)]]
                W2=[V[:,1]+c*V[:,0]for c in [0,1,-1,2,-2,Q(1,2),Q(-1,2)]]
                for x,y in itertools.product(W1,W2):
                    if time.monotonic()>deadline:break
                    S=x*y.T;required={t:0};stats['two_dyad_candidate']+=1
                    fail=False
                    # Check the failed arms first.
                    for i in J+[i for i in range(n)if i not in J and i!=t]:
                        z0=rank_constraint(M[i],S)
                        if z0 is False:fail=True;break
                        if z0 is not True:required[i]=z0
                    if fail:continue
                    stats['compatible_armwise']+=1
                    x0=solve(B[list(required),:],sp.Matrix(list(required.values())))
                    if x0 is not None:
                        Z=material(T,t,ax,u,v,q,S,B*x0)
                        assert Z is not None and len(Z)<n
                        return Z,dict(axis=ax,slot=t,kind='two-dyad',q=list(q),r=list(B*x0)),stats
    return None,None,stats
out=[];w=None
for h in R:
    if time.monotonic()>deadline:break
    J=I+h;T=tuple(prim(t)for t in compact(J));Z,W,K=search(T)
    if Z:
        assert expand(Z)==expand(T);w=lift(Z,J,'fixed-factor-transfer')
    print(h,dict(K),'witness',w,flush=True)
    out.append(dict(helpers=h,stats=dict(K),recipe=W))
    if w:break
with Path(f'FMM-A965-fixed-factor-two-dyad-transfers-offset{a.offset}.json').open('x')as file:
    json.dump(dict(results=out,witness=w),file,indent=2,default=str);file.write('\n')
print('TOTAL',len(out),'witness',w,flush=True)
