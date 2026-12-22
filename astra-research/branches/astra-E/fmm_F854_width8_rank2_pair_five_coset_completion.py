#!/usr/bin/env python3
"""Check all six fixed-five masks of the C1066 rational sharp companion by exact projective quotients."""
import sympy as s
from itertools import combinations
from functools import reduce
from itertools import product
import argparse

Q=s.Rational
U=s.Matrix([[Q(1,2),0,-Q(1,2)],[Q(1,2),1,Q(1,2)],[Q(1,2),-1,Q(1,2)]])
mat=lambda u:s.Matrix([[u[0],u[1]],[u[2],-u[0]]])
sl=lambda X:s.Matrix([Q(1,2)*(X[0,0]-X[1,1]),X[0,1],X[1,0]])
tr=lambda X:Q(1,2)*s.trace(X)
def vec(M):return s.Matrix(list(M))
def normalize(v):
    u=next(x for x in v if x)
    return tuple(s.cancel(x/u) for x in v)

def data(d):
    G=s.diag(*[1/reduce(lambda a,b:a*b,[d[i]-d[j] for j in range(3) if j!=i]) for i in range(3)])
    z=[s.eye(3)[:,i] for i in range(3)]
    Y=[mat(U[:,i]) for i in range(3)]
    X=[s.eye(4)[:,i].reshape(2,2) for i in range(4)]
    T=[s.Matrix.hstack(*[U.inv()*sl(x*y) for y in Y]) for x in X]
    B_star=s.Matrix([[tr(x*y) for y in Y] for x in X])
    C_star=s.Matrix([list(U.inv()*sl(x)) for x in X])
    L=[]
    for i in range(3):
        j,k=[w for w in range(3) if w!=i]
        c=G[j,j]*(d[j]-d[i])
        for z1,z2 in ((z[j]+z[k],z[j]-z[k]),(z[j]-z[k],z[j]+z[k])):
            u=G.inv()*c*z1
            L.append((u,z2))
    return L,T,B_star,C_star

def projrank(Vs,ts,which,omit,d):
    B=s.Matrix.hstack(*[vec(v) for v in Vs])
    M=B.row_join(vec(ts))
    assert B.rank()==5 and M.rank()==6
    N=s.Matrix.vstack(*[b.T for b in M.T.nullspace()])
    xs=s.symbols('w0:4')
    W=s.Matrix([[sum(xs[k]*N[i,3*k+j] for k in range(4)) for j in range(3)] for i in range(6)])
    I=[s.factor(W[list(inds),:].det()) for inds in combinations(range(6),3)]
    sols=set()
    for c in range(4):
        ys=xs[c+1:]
        ps=[s.expand(p.subs({xs[i]:Q(int(i==c)) for i in range(c+1)})) for p in I]
        if not ys:
            sol=[()] if not any(ps) else []
            dim=0
        else:
            g=s.groebner(ps,*ys,order='lex')
            if list(g)==[1]:
                dim=0;sol=[]
            elif g.is_zero_dimensional:
                dim=0;sol=s.solve_poly_system(list(g),*ys)
            else:
                print('nonfinite patch',d,omit,which,c,list(g),flush=True)
                return
        if sol is not None:
            for a in sol:sols.add((0,)*c+(1,)+tuple(a))
    base={normalize(s.Matrix(v).columnspace()[0]) for v in Vs}
    extra=sols-base
    N0=s.Matrix.vstack(*[b.T for b in B.T.nullspace()])
    TB=[]
    for a in sorted(sols,key=str):
        Wp=W.subs(dict(zip(xs,a)))
        r=Wp.rank()
        assert r<=2
        for ell in Wp.nullspace():
            mat=s.Matrix(a)*ell.T
            iso=(N0*vec(mat)).norm()==0
            ens=[]
            if iso:
                # The intersection tangent at p: four short diffs, three long diffs;
                # quotient by the scaling directions is unnecessary when their image vanishes.
                for i in range(4):ens.append(s.eye(4)[:,i]*ell.T)
                for i in range(3):ens.append(s.Matrix(a)*s.eye(3)[:,i].T)
                tangent=s.Matrix.hstack(*[N0*vec(t) for t in ens])
                test=N0*vec(ts)
                hit=(tangent.row_join(test)).rank()==tangent.rank()
                if hit:TB.append(a)
            else:TB.append(a)
    print('d',d,'omit',omit,'side',which,'sols',len(sols),'base',len(base),
          'extra',len(extra),'can_lift',len(TB),'directions',TB,flush=True)
    return TB

def run(d,omits):
    L,T,B_star,C_star=data(d)
    for o in omits:
        ls=[v for i,v in enumerate(L) if i!=o]
        D=s.Matrix.hstack(*[vec(u*v.T) for u,v in ls])
        Avec=[]
        for t in T:Avec.append(D.gauss_jordan_solve(vec(t))[0])
        ap=[s.Matrix([u[i] for u in Avec]) for i in range(5)]
        W_B=[ap[i]*ls[i][1].T for i in range(5)]
        W_C=[ap[i]*ls[i][0].T for i in range(5)]
        A=projrank(W_B,B_star,'B',o,d)
        B=projrank(W_C,C_star,'C',o,d)
        if A is not None and B is not None:
            print('PAIR',d,o,set(A)&set(B),flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--d',type=int,nargs=3,default=(-1,0,1))
    a.add_argument('--omit',type=int,nargs='*',default=list(range(6)))
    p=a.parse_args()
    run(tuple(map(Q,p.d)),p.omit)
