"""Resolve multiplicity profiles by exact support-basis matrices and rank-metric fibers."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--packet',type=int,default=0)
p.add_argument('--profiles',type=int,default=80);opt=p.parse_args()
deadline=time.monotonic()+opt.seconds
S=Path('fmm_a962_joint_same_axis_group_contacts.py').read_text()
a=opt;a.offset=0;a.limit=50
exec(S[S.index("s=Path('fmm_a951"):S.index('E=json.load')])
F0=json.load(open('FMM-A968-projected-multiplicity-oracle-offset0.json'))
Cases=[(r['helpers'],z)for r in F0 for z in r['axes']if z['answer']=='sat']
h,W=Cases[opt.packet];ax=W['axis'];u,v=[k for k in range(3)if k!=ax];J=I+h;T=tuple(prim(t)for t in compact(J))
def rk(A):
    return flint.fmpq_mat([[str(x)for x in r]for r in A.tolist()]).rref()[1]
G=collections.defaultdict(list)
for t in T:G[t[ax]].append(t)
L=list(G);m=len(L);X=sp.Matrix.hstack(*map(vec,L))
M=[]
for i in L:
    W0=G[i]
    M.append(sum((sp.Rational(t[3])*vec(t[u])*vec(t[v]).T for t in W0),sp.zeros(len(T[0][u]),len(T[0][v]))))
Y=[z3.Int('m'+str(i))for i in range(m)];S=z3.Solver()
S.add(z3.Sum(*Y)<=18,*[x>=0 for x in Y])
cuts={}
def add(J,r):
    J=tuple(sorted(set(J)))
    if not J or cuts.get(J,0)>=r:return False
    cuts[J]=r;S.add(z3.Sum(*[Y[j]for j in J])>=r);return True
for V in W['cuts']:add(V['lines'],V['rank'])
D=X.rank();win=None;fibs=[];exam_scoped=set();blocked=0
def mat_fiber(P,H,Q,C,Z):
    # one free shift matrix Z, with projection line equations checked on saturation.
    X0=[-P[i]/H[i]if H[i]else None for i in range(len(P))]
    for i,x in enumerate(X0):
        if x is None and rk(P[i])>Q[i]:return 'inconsistent',None
    eq=[];b=[];u,v=P[0].shape
    for i,j in itertools.combinations(range(len(P)),2):
        if X0[i] is None or X0[j] is None:continue
        D=X0[i]-X0[j];r=rk(D)
        if r>Q[i]+Q[j]:return 'inconsistent',None
        if r!=Q[i]+Q[j]:continue
        for ell in D.T.nullspace():
            for t in range(v):
                E=sp.zeros(u,v);E[:,t]=ell
                eq.append(list(E.reshape(u*v,1)));b.append((ell.T*X0[i])[t])
        for ell in D.nullspace():
            for t in range(u):
                E=sp.zeros(u,v);E[t,:]=ell.T
                eq.append(list(E.reshape(u*v,1)));b.append((X0[i]*ell)[t])
    possible=[x for x in X0 if x is not None]
    if eq:
        A=flint.fmpq_mat([[str(x)for x in r]+[str(y)]for r,y in zip(eq,b)])
        R,r=A.rref();x=[sp.Rational(0)]*(u*v);free=set(range(u*v))
        for i in range(r):
            j=next(j for j in range(u*v+1)if R[i,j])
            if j==u*v:return 'inconsistent',None
            x[j]=sp.Rational(str(R[i,u*v]));free.remove(j)
        possible.append(sp.Matrix(u,v,x))
        if not free:
            T=[q+j*possible[-1]for q,j in zip(P,H)]
            return ('solved',T)if sum(rk(w)for w in T)<=18 else ('inconsistent',None)
    for Z in possible:
        T=[q+j*Z for q,j in zip(P,H)]
        if sum(rk(w)for w in T)<=18:return 'solved',T
    return 'unknown',None
for it in range(opt.profiles):
    if time.monotonic()>deadline:break
    S.set(timeout=max(100,int(1000*min(3,deadline-time.monotonic()))))
    r=S.check()
    if r!=z3.sat:
        print('finished',r,'blocked_unknown',blocked,flush=True);break
    z=S.model();Q0=[z.eval(y).as_long()for y in Y];K=[i for i in range(m)if Q0[i]]
    X0=X[:,K];d=X0.rank();tk=tuple(K)
    print(it,'groups',len(K),'line rank',d,'m',Q0,'cuts',len(cuts),flush=True)
    if d<D:
        l=next(v for v in X0.T.nullspace()if any(v.T*X))
        v=l.T*X;W=sum((a*b for a,b in zip(v,M)),sp.zeros(*M[0].shape))
        assert add([i for i,x in enumerate(v)if x],rk(W))
        continue
    Q1=X0.gauss_jordan_solve(X)[0];Q1=Q1.subs({v:0 for v in Q1.free_symbols})
    P0=[sum((x*M[j]for j,x in enumerate(Q1[i,:])),sp.zeros(*M[0].shape))for i in range(len(K))]
    H0=sp.Matrix.hstack(*X0.nullspace())if len(K)>D else sp.zeros(len(K),0)
    n0=len(cuts);bad=False
    if tk not in exam_scoped:
        exam_scoped.add(tk)
        for z0 in range(1,1+H0.cols+1):
            if time.monotonic()>deadline:break
            for J0 in itertools.combinations(range(len(K)),z0):
                L0=H0[list(J0),:].T.nullspace()
                for y in L0:
                    if any(not x for x in y):continue
                    f=sp.zeros(len(K),1)
                    for i,x in zip(J0,y):f[i]=x
                    ell=X0.T.gauss_jordan_solve(f)[0]
                    ell=ell.subs({x:0 for x in ell.free_symbols});g=ell.T*X
                    cap=sum(Q0[i]for i,x in enumerate(g)if x)
                    R0=sum((x*M[i]for i,x in enumerate(g)if x),sp.zeros(*M[0].shape))
                    r0=rk(R0)
                    add([i for i,x in enumerate(g)if x],r0)
                    if r0>cap:bad=True
                if bad:break
            if bad:break
    if bad:continue
    status='unknown';V=None
    if H0.cols==0:
        if sum(rk(w)for w in P0)<=18:status='solved';V=P0
        else:status='inconsistent'
    if H0.cols==1:status,V=mat_fiber(P0,list(H0[:,0]),[Q0[i]for i in K],X0,None)
    fibs.append(dict(multiplicity=Q0,free_matrices=H0.cols,status=status,cuts_added=len(cuts)-n0))
    if status=='solved':
        T0=[]
        for i,A in zip(K,V):
            U=sp.Matrix.hstack(*A.columnspace())if any(A)else None
            if U is None:continue
            R0=U.gauss_jordan_solve(A)[0]
            for j in range(U.cols):
                z0=[None]*3;z0[ax]=L[i];z0[u]=bt(U[:,j]);z0[v]=bt(R0[j,:]);T0.append(prim(z0))
        assert len(T0)<=18 and expand(T0)==expand(T)
        win=lift(T0,J,f'fixed-fiber-{opt.packet}');print('VERIFIED',win,flush=True);break
    if status=='unknown':blocked+=1
    S.add(z3.Or(*[y!=q for y,q in zip(Y,Q0)]))
with Path(f'FMM-A970-exact-fixed-support-matrix-fibers-packet{opt.packet}.json').open('x')as file:
    json.dump(dict(helpers=h,axis=ax,cuts=len(cuts),tested=fibs,witness=win,speculative_blocks=blocked),
              file,indent=2);file.write('\n')
print('TOTAL',len(fibs),'witness',win,flush=True)
