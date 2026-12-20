"""Find new isolated rank-one lines in small rational paired spans."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--limit',type=int,default=8)
p.add_argument('--offset',type=int,default=0);p.add_argument('--width',type=int,default=5);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a962_joint_same_axis_group_contacts.py').read_text();exec(s[s.index("s=Path('fmm_a951"):s.index('E=json.load')])
raw=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text()
exec(raw[raw.index('def expand('):raw.index('def compact(')].replace('def expand(', 'def expand_phys('))
s=Path('fmm_a993_widthsix_joined_affine_deformations.py').read_text()
exec(s[s.index('def lift20('):s.index('def iprim(')].replace('FMM-A993-Q-full','FMM-A1051-Q-full'))
def ints(v):
    D=math.lcm(*(int(sp.denom(x))for x in v));z=[int(x*D)for x in v];g=math.gcd(*z)
    return tuple(x//(g if next(x for x in z if x)>0 else -g)for x in z)
def r0(v,p=101):
    return flint.nmod_mat([[x%p for x in z]for z in v],p).rank()
def mat(A):
    return sp.Matrix.hstack(*A.columnspace())if any(A)else sp.zeros(A.rows,0)
def key(A,B):
    return ints(A),ints(B)
def paired(T,ax):
    u,v=[k for k in range(3)if k!=ax];V=[tuple(ints(t[k])for k in (u,v))for t in T]
    Y=collections.defaultdict(list);S=set(V);out=[];probes=collections.Counter();ranks={}
    q0=sp.symbols('s')
    def form(z,i):
        A=[V[k][i]for k in z];m=(z,i);r=ranks.get(m)
        if r is None:
            r=r0(A)
            if r<len(z):r=flint.fmpz_mat(A).rank()
            ranks[m]=r
        return r
    def add(J,x):
        if not all(x):return
        r=len(J);pairs=list(itertools.combinations(range(r),2));P=dict(zip(pairs,x))
        scale=P[0,1]*P[0,2]/P[1,2]
        w=[sp.Rational(1),*[P[0,i]/scale for i in range(1,r)]]
        if any(scale*w[i]*w[j]!=P[i,j]for i,j in pairs):return
        M=sum((a*vec(V[i][0])*vec(V[i][1]).T for a,i in zip(w,J)),sp.zeros(len(T[0][u]),len(T[0][v])))
        if not any(M):return
        X=M[:,next(j for j in range(M.cols)if any(M[:,j]))];a0=next(i for i,x in enumerate(X)if x);Y=M[a0,:].T/X[a0]
        if X*Y.T!=M:return
        k=key(X,Y)
        if k not in S:
            S.add(k);out.append(k);probes['fresh']+=1
    for s in range(3,a.width+1):
        for ni,J in enumerate(itertools.combinations(range(len(T)),s)):
            if ni%127==0 and time.monotonic()>deadline:return out,dict(probes)
            u0=form(J,0);v0=form(J,1);probes['tested']+=1
            if u0+v0>s+1 or min(u0,v0)<=1:continue
            probes['dimension_survivors']+=1
            U=sp.Matrix([V[j][0]for j in J]);V0=sp.Matrix([V[j][1]for j in J])
            U=U[:,list(U.rref()[1])];V0=V0[:,list(V0.rref()[1])]
            P=list(itertools.combinations(range(s),2));J0=list(itertools.combinations(range(U.cols),2));J1=list(itertools.combinations(range(V0.cols),2))
            K=sp.Matrix([[(U[i,a]*U[j,b]-U[i,b]*U[j,a])*(V0[i,c]*V0[j,d]-V0[i,d]*V0[j,c])
                          for i,j in P]for (a,b),(c,d)in itertools.product(J0,J1)])
            N=K.nullspace()
            if not N:continue
            probes['kernel'+str(len(N))]+=1
            if len(N)==1:add(J,list(N[0]))
            elif len(N)==2:
                add(J,list(N[1]))
                V1=N[0]+q0*N[1];Q1=dict(zip(P,V1));R=None
                for i,j in P:
                    if i==0:continue
                    p=sp.Poly(Q1[i,j]*Q1[0,1]*Q1[0,2]-Q1[0,i]*Q1[0,j]*Q1[1,2],q0)
                    if not p.is_zero:R=p if R is None else sp.gcd(R,p)
                    if R is not None and R.degree()==0:break
                roots=[0,1,-1,2,-2] if R is None else [x for x in sp.roots(R)if x.is_Rational]
                for x in roots:add(J,list(V1.subs(q0,x)))
            else:
                for t in N:add(J,list(t))
                for i,j in itertools.combinations(range(len(N)),2):
                    for z in (-1,1):add(J,list(N[i]+z*N[j]))
    return out,dict(probes)
def graft(T,ax,extra):
    u,v=[k for k in range(3)if k!=ax];Y=sp.zeros(len(T[0][u])*len(T[0][v]),len(T[0][ax]))
    B=[]
    for z in T:
        X=vec(z[u])*vec(z[v]).T;Y+=sp.Rational(z[3])*X.reshape(Y.rows,1)*vec(z[ax]).T
        B.append(key(z[u],z[v]))
    P=list(dict.fromkeys(B+extra));C=[(vec(u)*vec(v).T).reshape(Y.rows,1)for u,v in P]
    D=sp.Matrix.hstack(*C)
    for it in range(100):
        if time.monotonic()>deadline:break
        J=list(range(len(P)))
        if it:rng.shuffle(J)
        E=D[:,J];K=list(E.rref()[1]);G=E[:,K];X=G.gauss_jordan_solve(Y)[0]
        K0=[i for i in range(len(K))if any(X[i,:])]
        if len(K0)>=len(T):continue
        S=[]
        for i in K0:
            t=[None]*3;t[u],t[v]=P[J[K[i]]];t[ax]=bt(X[i,:]);S.append(prim(t))
        return S
    return None
E=[z for f in glob.glob('FMM-A993-widthsix-affine-deformations-offset*.json')for z in json.load(open(f))['results']if z['seed']]
out=[];win=None
for e in E[:a.limit]:
    if time.monotonic()>deadline:break
    W=json.load(open(e['seed']));S=I+e['helpers'];J0=[list(sp.Matrix([F[k][i]for i in S]).rref()[1])for k in 'uvw']
    Z=[tuple(tuple(Q(W[k][i][j])for j in J)for k,J in zip('uvw',J0))for i in range(293,313)]
    assert expand_phys(Z)==expand_phys(compact(S));T=tuple(prim(t)for t in Z)
    for ax in range(3):
        if time.monotonic()>deadline:break
        extra,C=paired(T,ax);V=graft(T,ax,extra)
        if V is not None:
            assert expand(V)==expand(T);win=lift20(V,S,f'sparse-segre-{ax}')
        print(e['helpers'],ax,C,len(extra),win,flush=True)
        out.append(dict(helpers=e['helpers'],axis=ax,new_dyads=extra,counts=C,witness=win))
        if win:break
    if win:break
with Path(f'FMM-A1051-sparse-segre-sections-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),sum(len(x['new_dyads'])for x in out),'witness',win,flush=True)
