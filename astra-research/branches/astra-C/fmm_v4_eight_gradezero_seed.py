"""Exact V4 partial witness: 8 grade-zero terms; all pure constraints of the missing line."""
from itertools import product, permutations
from pathlib import Path
import math
import argparse,json
import numpy as np
import sympy as sp
from scipy.optimize import least_squares
from fmm_v4_laderman_search import Model

V=((0,0,2),(0,0,1),(0,0,3))
G=np.array([[V[f][i]^V[(f+1)%3][j] for i,j in product(range(3),repeat=2)] for f in range(3)])
P=sp.Matrix([[1,1],[1,-1]])
D=sp.Matrix([[-1,1],[1,1]])/2
u=(1,-1,2,-2)
x=(sp.Matrix([1,0]),sp.Matrix([0,1]),sp.Matrix([1,1]),sp.Matrix([1,-1]))
y=(sp.Matrix([1,1]),sp.Matrix([1,1]),sp.Matrix([1,0]),sp.Matrix([0,1]))
PS=[(p,q,p^q) for p,q in product(range(4),repeat=2)]
ALL=np.array([T for T in product(range(9),repeat=3) if not G[0,T[0]]^G[1,T[1]]^G[2,T[2]]],dtype=np.int64).T
TARGET=np.array([int(a%3==b//3 and b%3==c//3 and c%3==a//3) for a,b,c in ALL.T],float)
cgrade=np.array([(G[0,a],G[1,b],G[2,c]) for a,b,c in ALL.T])

def pos(spg=0,spn=0):
    return [int(i) for i in np.flatnonzero(G[spn]==spg)]
def expr_form(F,ns=2):
    vs=sp.symbols('t:'+str(ns*ns)); M=sp.Matrix(ns,ns,vs)
    e=sp.expand(F(M))
    assert e.subs({v:0 for v in vs})==0
    return [e.coeff(v) for v in vs]
def coord(i,j):
    return i*2+j
def seed(extra=(0,1),pairpivot=None,tau=1):
    tau=sp.sympify(tau)
    x=(sp.Matrix([1,0]),sp.Matrix([0,1]),sp.Matrix([1,1]),sp.Matrix([1,-tau]))
    y=(sp.Matrix([1,1]),sp.Matrix([1,tau]),sp.Matrix([1,0]),sp.Matrix([0,1]))
    fp=lambda W: np.array([[t.subs(tau,1) if hasattr(t,"subs") and tau.free_symbols else t for t in s] for s in W],float)
    F=sp.Matrix([list(a*b.T) for a,b in zip(x,y)])
    assert F.det()!=0
    Q=F.inv()
    Aphys=[expr_form(lambda X:(X*P)[i,0]/P[i,0]-(X*P)[i,1]/P[i,1]) for i in (0,1)]
    Bphys=[expr_form(lambda Y:(Y*P)[0,j]/P[0,j]-(Y*P)[1,j]/P[1,j]) for j in (0,1)]
    rows=[];rat=[]
    for s in range(4):
        M=D.multiply_elementwise(x[s]*y[s].T)
        j=next(j for j in (0,1) if M[0,j] or M[1,j])
        a=M[:,j]
        i=next(i for i in (0,1) if a[i])
        b=sp.Matrix([M[i,k]/a[i] for k in (0,1)])
        # Normalize the rank-one matrices to the two parity relations.
        scale0=(-2,-2,2,-2)[s]
        a*=scale0; b/=scale0
        A=[sum(a[i]*Aphys[i][k] for i in (0,1)) for k in range(4)]
        B=[sum(b[j]*Bphys[j][k] for j in (0,1)) for k in range(4)]
        C=expr_form(lambda Z:sum(Q[2*i+j,s]*(P.inv()*Z)[j,i] for i,j in product(range(2),repeat=2)))
        W=[[sp.S.Zero for _ in range(9)] for __ in range(3)]
        for f,W0 in enumerate((A,B,C)):
            for idx,c in zip(pos(0,f),W0):W[f][idx]=c
        # Grade one scalar is Z_(Codd,Aodd); grade one vectors are X(Aeven,Bodd)
        # and Y(Bodd,Ceven), in increasing coordinate order.
        for f,W1 in enumerate((list(x[s]),list(P*y[s]),[sp.S.One])):
            for idx,c in zip(pos(1,f),W1):W[f][idx]=c
        rat.append(W)
        if pairpivot==s:
            rows.append((list(range(2)),[],fp(W),G<=1))
        else:
            rows.append((list(range(4)),[],fp(W),np.ones((3,9),bool)))
    for n,(i,j) in enumerate(product(range(2),repeat=2)):
        A=expr_form(lambda X:(X*P)[i,j]); B=expr_form(lambda Y:(Y*P)[i,j])
        C=expr_form(lambda Z:(P.inv()*Z)[j,i]/P[i,j])
        W=[[sp.S.Zero for _ in range(9)] for __ in range(3)]
        for f,W0 in enumerate((A,B,C)):
            for idx,c in zip(pos(0,f),W0):W[f][idx]=c
        rat.append(W)
        if pairpivot is None:
            e=(2 if n==extra[0] else 3 if n==extra[1] else 0)
        else:
            e=2 if n in extra else 3
        mask=(G==0)|((G==e) if e else False)
        rows.append((list(range(2 if e else 1)),[],fp(W),mask))
    good=0
    for j,(a,b,c) in enumerate(ALL.T):
        if max(cgrade[j])>1:continue
        z=sp.simplify(sum(s[0][a]*s[1][b]*s[2][c] for s in rat))
        if z!=int(TARGET[j]):
            raise ArithmeticError(("atlas mismatch",j,(a,b,c),z,TARGET[j]))
        good+=1
    return rows,rat,good

def numeric(rows,noise,seedid,steps):
    M=Model(rows,ALL,TARGET)
    U=M.U0.copy()
    # Model rescales for canonical orbit representatives; these rows are
    # already effective orbit-sum coefficients, so restore the supplied values.
    U=np.array([x[2] for x in rows])[M.mask]
    allow=np.broadcast_to(G[None,:,:]>1,M.mask.shape)[M.mask]
    rng=np.random.default_rng(seedid)
    def fill(t):
        A=U.copy();A[allow]=t
        return A
    def fun(t):return M.f(fill(t))
    def jac(t):return M.jac(fill(t))[:,allow]
    v=rng.standard_normal(allow.sum())*noise
    out=least_squares(fun,v,jac=jac,method='trf',max_nfev=steps,ftol=3e-13,gtol=1e-11,xtol=3e-13)
    ans=fill(out.x)
    return float(np.linalg.norm(out.fun)),ans,M.mask

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument('--restarts',type=int,default=5);p.add_argument('--steps',type=int,default=300)
    p.add_argument('--out',required=True)
    p.add_argument('--signature-3free',action='store_true')
    arg=p.parse_args()
    best=99;rec=[];fname=Path(arg.out)
    tasks=product(((0,3),(1,2)),range(4)) if arg.signature_3free else ((e,None) for e in permutations(range(4),2))
    for extra,pairpivot in tasks:
     rows,W,matched=seed(extra,pairpivot)
     print('known_exact',matched,'of',len(TARGET),'unknowns',sum((v[3]&(G>1)).sum() for v in rows),'assignment',extra,flush=True)
     for rep in range(arg.restarts):
      val,U,mask=numeric(rows,[.25,.5,1.0,1.6,.8][rep%5],rep*27+extra[0]*9+extra[1],arg.steps)
      e=dict(assignment=extra,pairpivot=pairpivot,restart=rep,error=val,norm=float(np.max(np.abs(U))))
      print(e,flush=True);rec.append(e)
      if val<best:
       best=val;np.savez_compressed(fname.with_suffix('.best.npz'),u=U,mask=mask,eq=ALL,E=TARGET,error=val)
      fname.write_text(json.dumps(dict(records=rec,best=best,exact=False),indent=2))
