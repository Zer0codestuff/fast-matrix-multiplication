"""Padé reconstruction, exact replay, and rank-collapse scout for a non-stabilizer direction."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from collections import Counter
import json,math
from sympy import Matrix, Rational, Poly, QQ, factor, symbols
from sympy.polys.fields import field
from audit_F_DPS201_rank17_formal_curve import retA,T
from invariant_gauge import norm
from verify_tensor import read,check

def rat(a):a=Q(a);return Rational(int(a.numerator),int(a.denominator))

def pade_rows(C,S):
    N=len(C)-1
    for d in range(N+1):
        for m in range(d+1):
            n=d-m
            if m:
                U=Matrix([[C[k-j] if k>=j else 0 for j in range(1,m+1)] for k in range(n+1,N+1)])
                V=Matrix([-C[k] for k in range(n+1,N+1)])
                try:q=U.gauss_jordan_solve(V,freevar=True)
                except ValueError:continue
                if len(q[2]):continue
                Q0=[1,*list(q[0])]
            elif any(C[n+1:]):continue
            else:Q0=[1]
            W=[sum(C[k-j]*a for j,a in enumerate(Q0) if k>=j) for k in range(n+1)]
            if not all(sum(C[k-j]*a for j,a in enumerate(Q0) if k>=j)==0 for k in range(n+1,N+1)):continue
            return list(map(Q,W)),list(map(Q,Q0))
    return list(map(Q,C)),[Q(1)]

def mk(P,v,K):
    return sum((K(rat(a))*v**i for i,a in enumerate(P) if a),K.zero)
def ev(f,t):
    v=f.numer.evaluate(0,t)/f.denom.evaluate(0,t)
    return Q(str(v))
def addto(D,F):
    for A,B,C in F:
        for i,j,k in product(range(8),repeat=3):
            if A[i] and B[j] and C[k]:D[64*i+8*j+k]+=A[i]*B[j]*C[k]

def atom(V):
    w,Q0=norm([[(i,a) for i,a in enumerate(t) if a] for t in V],Q(1))
    return (w,Q0)

def main():
    H=json.load(open('audit_F_DPS201_rank17_formal_curve_result.json'))
    B=next(h for h in H if h['tangent']==3)
    assert B['certified_order']>=6
    A,J,H0=retA()
    S=[{tuple(t):rat(Q(q)) for t,q in v} for v in B['series']]
    K,t=field('t',QQ);x=symbols('t')
    F0=[];sizes=Counter()
    for i in range(len(T)):
        W=[]
        for k in range(3):
            R=[]
            for j in range(8):
                V=[int(A[i][k][j]),*[v.get((i,k,j),0) for v in S]]
                P,Q0=pade_rows(V,x)
                f=mk(P,t,K)/mk(Q0,t,K)
                sizes[(len(P)-1,len(Q0)-1)]+=1
                R.append(f)
            W.append(R)
        F0.append(W)
    print('degrees',dict(sizes),flush=True)
    U=[K.zero]*512
    addto(U,F0)
    target=[K.zero]*512
    addto(target,[[[K(rat(Q(int(a)))) for a in b] for b in a] for a in A])
    diff=sum(a!=b for a,b in zip(U,target))
    ret=dict(pade_degree_profile={str(k):v for k,v in sizes.items()},exact_tensor_mismatches=diff)
    Path('audit_F_DPS201_rank17_rational_curve_result.json').write_text(json.dumps(ret,indent=2)+'\n')
    print('mismatches',diff,flush=True)
    if diff:return
    q=dict(factors=[[[str(x.as_expr()) for x in f] for f in t] for t in F0])
    Path('audit_F_DPS201_rank17_rational_curve_factors.json').write_text(json.dumps(q,indent=2)+'\n')
    roots=set();poles=set()
    for U in F0:
        for W in U:
            for z in W:
                poles.update(Q(t) for t in Poly(z.denom.as_expr(),x,domain=QQ).ground_roots())
    for k in range(3):
        q,p=(k+1)%3,(k+2)%3
        S=Matrix([[(t0[q][i]*t0[p][j]).as_expr() for i,j in product(range(8),repeat=2)] for t0 in F0])
        M=S.subs(x,0);_,piv=M.rref()
        if len(piv)!=len(F0):
            print('input rank deficient axis',k,len(piv),flush=True)
            roots.add(Q(0));continue
        L=S[:,list(piv)]
        # Clear one common denominator per product row to get a polynomial determinant.
        d=[]
        for i in range(L.rows):
            v=Poly(1,x,domain=QQ)
            for e in L[i,:]:v=v.lcm(Poly(e.as_numer_denom()[1],x,domain=QQ))
            d.append(v.as_expr())
        Z=Matrix(L.rows,L.cols,lambda i,j:(L[i,j]*d[i]).cancel())
        g=Poly(Z.det(method='domain-ge'),x,domain=QQ)
        r=list(g.ground_roots())
        print('axis',k,'det',factor(g.as_expr()),'roots',r,flush=True)
        roots.update(Q(t) for t in r)
    R=[]
    for a in sorted(roots-poles):
        V=[[[ev(x,a) for x in f] for f in t] for t in F0]
        R.append(dict(parameter=str(a),pair_ranks=[Matrix([[product2(U[k],U[(k+1)%3],h) for h in range(64)] for U in V]).rank() for k in range(3)],
                      integer_products=sum(atom(U)[0].denominator==1 for U in V)))
    ret|=dict(exact_curve=True,rational_poles=sorted(map(str,poles)),rank_scout=R)
    Path('audit_F_DPS201_rank17_rational_curve_result.json').write_text(json.dumps(ret,indent=2)+'\n')
def product2(a,b,i):return a[i//8]*b[i%8]
if __name__=='__main__':main()
