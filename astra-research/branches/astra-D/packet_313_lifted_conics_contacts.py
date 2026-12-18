"""Finite contacts from the exact reparametrizations exposed by the Jacobian."""
from collections import Counter, defaultdict
from itertools import product,combinations
from fractions import Fraction as Q
import json,math
from pathlib import Path
import numpy as np
from sympy import Matrix, Poly, QQ, factor, symbols, Rational, expand
import packet_313_cross_conics as X
from packet_18_multimode_pivot_beam import nparen, primitive
from packet_18_saturated_segre_lifts import smith

def qv(a):return Q(a)
def qr(a):return Rational(int(a.numerator),int(a.denominator))

def factor_chart(ids,ax):
    U=X.A[ax][list(ids)]
    S,H,C=smith(U.T.tolist())
    B=Matrix(H);_,k=B.rref();k=list(k);V=B[:,k].inv()
    Z=Matrix(U[:,k])*V;assert Z*B==Matrix(U)
    def coord(a):
        s=Matrix(1,len(k),[int(a[j]) for j in k])*V
        if s*B!=Matrix(1,len(a),list(map(int,a))):return None
        return s
    def expand(v):return tuple(Q(a) for a in Matrix(1,len(v),[qr(Q(x)) for x in v])*B)
    return B,Z,coord,expand

def roots(f,t):
    f=Poly(f,t,domain=QQ)
    if f.is_zero:return set()
    return {Q(q) for q in f.ground_roots()}

def compatibility(U,V):
    p=next(i for i,v in enumerate(V) if v)
    H=[expand(U[p]*v-u*V[p]) for u,v in zip(U,V)]
    P=[f for f in H if f]
    if not P:return set()
    t=symbols('t')
    G=Poly(P[0],t,domain=QQ)
    for f in P[1:]:G=G.gcd(Poly(f,t,domain=QQ))
    return {Q(r) for r in G.ground_roots()}

def run0(ids):
    chart={ax:factor_chart(ids,ax) for ax in (1,2)}
    dims=[chart[k][1].shape[1] for k in (1,2)]
    short=1 if dims[0]==2 else 2
    long=3-short; n=chart[long][1].shape[1]
    F=Matrix([list(np.outer(list(chart[short][1][i,:]),list(chart[long][1][i,:])).ravel()) for i in range(len(ids))])
    assert F.rank()==len(ids)
    K=F.nullspace()
    assert len(K)==n-1
    t=symbols('t')
    M=Matrix([[v[j]+t*v[j+n] for j in range(n)] for v in K])
    if n==2:f=[M[0,1],-M[0,0]]
    else:f=list(M[0,:].cross(M[1,:]))
    fs=[Poly(w,t,domain=QQ) for w in f if w]
    g=fs[0]
    for f0 in fs[1:]:g=g.gcd(f0)
    w=[Poly(v,t,domain=QQ).exquo(g).as_expr() if v else 0 for v in f]
    u=[1,t]
    assert (M*Matrix(w)).applyfunc(expand).is_zero_matrix
    b0,_,_,liftS=chart[short]
    b1,_,_,liftL=chart[long]
    R=Matrix(1,2*n,[x*y for x,y in product(u,w)]);_,p=F.rref();p=list(p)
    c=(R[:,p]*F[:,p].inv()).applyfunc(expand)
    assert (R-c*F).applyfunc(expand).is_zero_matrix
    known=[set(tuple(map(int,z)) for z in G) for G in X.A]
    old=tuple(X.T[j] for j in ids);oldscore=X.cost(old)
    hitS=defaultdict(set);hitL=defaultdict(set);hitA=defaultdict(set)
    for h in range(len(X.T)):
        if h in ids:continue
        qq=chart[short][2](X.A[short][h])
        if qq is not None and qq[0]:
            hitS[Q(qq[1]/qq[0])].add(h)
        qq=chart[long][2](X.A[long][h])
        if qq is not None:
            for t0 in compatibility(w,list(qq)):hitL[t0].add(h)
        for i,j in permutations_2(range(len(ids))):
            a=nparen(X.A[0][ids[i]].tolist(),X.A[0][ids[j]].tolist(),X.A[0][h].tolist())
            if a is None:continue
            # A'_i = A_i - (c_i/c_j)* w_j/w_i A_j.
            ratio=-a*X.T[ids[i]][0]/X.T[ids[j]][0]
            for t0 in roots(c[i]-qr(ratio)*c[j],t):hitA[t0].add((i,j,h))
    RQ={*hitS,*hitL,*hitA}
    probe={Q(a,b) for a,b in product(range(-25,26),range(1,13))}
    new_contacts=[];allint=0;best=None
    for v in sorted(RQ|probe,key=lambda z:(z not in RQ,abs(z.numerator)+z.denominator,z)):
        if abs(v.numerator)>10**5 or v.denominator>10**5:continue
        u0=[Q(1),v];v0=[Q(w0.subs(t,qr(v))) if hasattr(w0,'subs') else Q(w0) for w0 in w]
        b,z1=primitive(liftS(u0));d,z2=primitive(liftL(v0))
        if not b or not d:continue
        U=[None,None];U[short-1]=z1;U[long-1]=z2
        RS=[Q(h.subs(t,qr(v)))/(b*d) for h in c]
        F0=[tuple(int(z) for z in row) for row in X.A[0][list(ids)]]
        for j,h in enumerate(RS):
            if not h:continue
            C0=[X.T[ids[j]][0]*a/h for a in F0[j]]
            VV=[]
            for i0,j0 in enumerate(ids):
                if i0==j:
                    w0,Z=primitive(C0)
                    VV.append((w0,Z,*U))
                else:
                    w0,Z=primitive([X.T[j0][0]*u-RS[i0]*v for u,v in zip(F0[i0],C0)])
                    VV.append((w0,Z,*[tuple(int(z) for z in X.A[a][j0]) for a in (1,2)]))
            s=X.cost(VV)
            if not s[-1] or s[:2]>oldscore[:2]:continue
            allint+=1
            con=[]
            for i0,j0 in enumerate(ids):
                for ax in range(3):
                    a=VV[i0][ax+1]
                    if a==tuple(X.A[ax][j0]) or a not in known[ax]:continue
                    con.extend((i0,ax,h0) for h0,t0 in enumerate(X.A[ax]) if h0 not in ids and tuple(t0)==a)
            if con or s[:2]<oldscore[:2]:
                b=dict(t=str(v),old=oldscore,new=s,replaced=j,contacts=con,replacement=X.encode(VV))
                new_contacts.append(b)
    Q0=dict(ids=ids,dims=dims,short_factor=short,long_factor_polynomials=[str(factor(x)) for x in w],
       exceptional_fibers=[str(x) for x in g.ground_roots()],parameter_contacts=[len(hitS),len(hitL),len(hitA)],
       ring_preserving_scanned=allint,contact_count=len(new_contacts),contact_witnesses=new_contacts)
    print({k:v for k,v in Q0.items() if k!='contact_witnesses'},flush=True)
    return Q0

def permutations_2(r):
    for i,j in combinations(r,2):yield i,j;yield j,i

if __name__=='__main__':
    O=[]
    for ids in ((270,287,147),(152,271,41,168),(83,159,10,85)):
        O.append(run0(ids))
        Path('packet_313_lifted_conics_contacts_result.json').write_text(json.dumps(O,indent=2)+'\n')
