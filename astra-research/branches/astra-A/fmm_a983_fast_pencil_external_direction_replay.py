"""Reconstruct shared nonnative factor directions from saturated slice pencils."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=8)
p.add_argument('--seconds',type=int,default=95);p.add_argument('--pencils',type=int,default=3500);p.add_argument('--seed-file',required=True);p.add_argument('--tag',required=True)
a=p.parse_args();deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
s=Path('fmm_a974_two_external_cocircuit_occupancy.py').read_text();exec(s[s.index('def rk('):s.index('def run(')])
D0=json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))
H0={tuple(z['helpers']):z['unknown']for z in json.load(open(a.seed_file))}
def intvec(v):
    D=math.lcm(*(int(sp.denom(x))for x in v));return tuple(int(x*D)for x in v)
def matmod(A):
    return np.array([[int(sp.numer(x))*pow(int(sp.denom(x)),-1,101)%101 for x in r]for r in A.tolist()],dtype=np.int64)
def rk101(M):
    return flint.nmod_mat((M%101).tolist(),101).rank()
def run(E,m):
    ax=E['axis'];u,v=[k for k in range(3)if k!=ax];T=compact(I+E['helpers'])
    L=[tuple(x)for x in E['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
    W=sp.Matrix(L);assert W.rank()==W.cols
    Z=[sp.zeros(len(T[0][u]),len(T[0][v]))for j in L]
    for t in T:
        v0=list(t[ax]);f=math.gcd(*v0)*(1 if next(x for x in v0 if x)>0 else -1)
        Z[S[tuple(x//f for x in v0)]]+=f*sp.Matrix(t[u])*sp.Matrix(t[v]).T
    P=[i for i in W.T.rref()[1]]
    V0=W[P,:].inv()
    D=E['cuts'];F=[]
    for i,z in enumerate(D):
        Y=sp.zeros(n,1)
        for j,c in zip(z['J'],z['y']):Y[j]=c
        V=V0*Y[P,:];f=intvec(V);Y=W*sp.Matrix(f)
        M=sum((Y[i]*Z[i]for i in range(n)if Y[i]),sp.zeros(*Z[0].shape))
        F.append((f,Y,M,matmod(M)))
    G=[];obstruction=None;cases=0;bad=0;T0=sp.symbols('t');probes=0
    for i,j in itertools.combinations(range(len(D)),2):
        if time.monotonic()>deadline or probes>=a.pencils:break
        probes+=1;f,y,A,At=F[i];g,z,B,Bt=F[j]
        cap=sum(mi for mi,a,b in zip(m,y,z)if a or b)+2
        if cap>max(A.rows,A.cols):continue
        hi=max(rk101(np.concatenate([At,Bt],axis=k))for k in range(2))
        if hi>cap:
            obstruction=dict(reason='pencil-flattening',pair=[i,j],capacity=cap,rank_lower=hi);break
        if cap>min(A.rows,A.cols):continue
        P0=None
        for ell in (0,-1,1,2,-2,3):
            r=rk101(At+ell*Bt)
            if r==cap:P0=A+ell*B;break
        if P0 is None:continue
        cases+=1
        J=list(P0.rref()[1]);K=list(P0[:,J].T.rref()[1]);assert len(J)==len(K)==cap
        A1=A[K,J];B1=B[K,J]
        # Exact polynomial interpolation.  It is enough to use one
        # nonzero maximal minor of the saturated pencil.
        Y0=[]
        for h in range(cap+1):
            X=A1+h*B1;q=flint.fmpz_mat([[int(z)for z in row]for row in X.tolist()]).det()
            Y0.append((h,int(q)))
        V1=[q for _,q in Y0];w=sp.Poly(1,T0);p=sp.Poly(0,T0)
        for k in range(len(V1)):
            p+=V1[0]*w
            V1=[V1[j+1]-V1[j]for j in range(len(V1)-1)]
            w*=sp.Poly((T0-k)/(k+1),T0)
        div=sp.Poly(1,T0)
        for k,r in enumerate(m):
            if r and (y[k]or z[k]):div*=sp.Poly(y[k]+T0*z[k],T0)**r
        q,h=sp.div(p,div)
        if not h.is_zero or q.degree()>2:
            obstruction=dict(reason='native-factor-divisibility',pair=[i,j],capacity=cap,rows=K,cols=J,
                             p=str(p.as_expr()),divisor=str(div.as_expr()));break
        W1=list(sp.roots(q).items())
        if sum(r for z0,r in W1)!=q.degree()or any(not z0.is_Rational for z0,r in W1):
            obstruction=dict(reason='no-Q-roots',pair=[i,j],capacity=cap,rows=K,cols=J,
                             p=str(p.as_expr()),divisor=str(div.as_expr()),quotient=str(q.as_expr()));break
        roots=sum(([str(z0)]*r for z0,r in W1),[])+[None]*(2-q.degree())
        assert len(roots)==2
        H=[g if t is None else intvec(sp.Matrix(f)+sp.Rational(t)*sp.Matrix(g))for t in roots]
        G.append(dict(pair=[i,j],capacity=cap,minor=[K,J],p=str(p.as_expr()),
                      divisor=str(div.as_expr()),quotient=str(q.as_expr()),roots=roots,eqs=H))
    N=None;leaves=0;states=0
    if not obstruction and G:
        states=[(sp.eye(W.cols),sp.eye(W.cols))];cons=[]
        def key(M):return tuple(tuple(row)for row in M.T.rref()[0].tolist()if any(row))
        for i,E0 in enumerate(G):
            if time.monotonic()>deadline or len(states)>512:break
            Q=sp.Matrix([F[j][0]for j in E0['pair']])
            X,Y=map(lambda x:sp.Matrix([x]),E0['eqs'])
            new={}
            for U,V in states:
                for A0,B0 in [(X,Y),(Y,X)]:
                    a0,b0=A0*U,B0*V
                    U0=U if not any(a0)else U*sp.Matrix.hstack(*a0.nullspace())
                    V0=V if not any(b0)else V*sp.Matrix.hstack(*b0.nullspace())
                    if not U0.cols or not V0.cols or not any(Q*U0)or not any(Q*V0):continue
                    if U0.cols<U.cols and any(not any(M*U0)for M in cons):continue
                    if V0.cols<V.cols and any(not any(M*V0)for M in cons):continue
                    new[(key(U0),key(V0))]=(U0,V0)
            states=list(new.values());states_count=len(states)
            cons.append(Q)
            if not states:break
        else:i=len(G)-1
        done=not states or len(cons)==len(G)
        leaves=[[U.cols,V.cols,[intvec(U[:,j])for j in range(U.cols)],
                                [intvec(V[:,j])for j in range(V.cols)]]for U,V in states]
        if done and not leaves:obstruction=dict(reason='incompatible-pencils',visited=len(cons))
        N=dict(complete=done,leaves=leaves,visited=len(cons))
    return dict(helpers=E['helpers'],profile=m,probes=probes,saturated=cases,pencils=G,
                exclusion=obstruction,external_direction_spaces=N)
out=[]
for E in D0:
    if E['helpers']not in R:continue
    for m in H0.get(tuple(E['helpers']),[]):
        if time.monotonic()>deadline:break
        C=run(E,m);out.append(C)
        print(E['helpers'],C['probes'],C['saturated'],C['exclusion'],
              [x[:2]for x in C['external_direction_spaces']['leaves']][:8]if C['external_direction_spaces'] else None,flush=True)
with Path(f'FMM-A983-fast-pencil-externals-{a.tag}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(out),collections.Counter(x['exclusion']['reason']if x['exclusion']else 'open' for x in out),flush=True)
