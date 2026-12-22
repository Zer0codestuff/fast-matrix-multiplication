"""Non-native exact lines: compute every exceptional paired rank-drop over char. zero."""
from pathlib import Path
import itertools as it,collections as co,json
from fractions import Fraction as Q
import sympy as sp
from sympy.polys.matrices import DomainMatrix
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies,envelope
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load,qcoeff
t=sp.Symbol('t')
def pivots(V):
    P={}
    for F in V:
        D=residue(F,P)
        if D:
            k=min(D);u=D[k];P[k]={j:v/u for j,v in D.items()}
    return P
def residue(F,P):
    X=F.copy()
    for k,Y in P.items():
        a=X.get(k,0)
        if a:m.add(X,Y,-a)
    return X
def outer(A,B):
    return {36*j+k:a*b for j,a in A.items()for k,b in B.items()}
def changed(S,X):
    A=co.defaultdict(lambda:[{}, {}, {}])
    for j,c in X.items():
        i,v=divmod(j,108);h,k=divmod(v,36);A[i][h][k]=c
    return dict(A)
def quotient(S,A,h):
    a,b=(h+1)%3,(h+2)%3
    I=[i for i in A if A[i][a]or A[i][b]]
    C=pivots(m.paired([F for i,F in enumerate(S)if i not in I],h))
    assert len(C)==len(S)-len(I)
    R=[]
    for i in I:
        D=[outer(S[i][a],S[i][b]),outer(A[i][a],S[i][b]),outer(A[i][a],A[i][b])]
        m.add(D[1],outer(S[i][a],A[i][b]),1)
        R.append([residue(V,C)for V in D])
    V=sorted(set().union(*(L.keys()for K in R for L in K)))
    P=[]
    for k in V:P.append([sp.Poly(sum(Z[j].get(k,0)*t**j for j in range(3)),t,domain=sp.QQ) for Z in R])
    assert len(pivots(({i:Q(v.nth(0))for i,v in enumerate(Row)if v.nth(0)} for Row in P)))==len(I)
    return P,I
def square(A,n):
    P={};R=[]
    for U in A:
        V={i:Q(v.nth(0))for i,v in enumerate(U)if v.nth(0)}
        V=residue(V,P)
        if V:
            k=min(V);x=V[k];P[k]={i:v/x for i,v in V.items()};R.append(U)
        if len(R)==n:break
    assert len(R)==n
    A=DomainMatrix.from_Matrix(sp.Matrix([[p.as_expr()for p in V]for V in R]))
    return sp.Poly(A.domain.to_sympy(A.det()),t,domain=sp.QQ)
def rankf(A,G):
    D={}
    for P in A:
        W={j:a for j,q in enumerate(P)if not (a:=q.rem(G)).is_zero}
        while W:
            k=min(W);v=W[k]
            if k not in D:
                a=v.invert(G)
                D[k]={i:(p*a).rem(G)for i,p in W.items()};break
            for i,p in D[k].items():
                a=(W.get(i,sp.Poly(0,t,domain=sp.QQ))-v*p).rem(G)
                if a.is_zero:W.pop(i,None)
                else:W[i]=a
    return len(D)
def evalreal(S,A,x):
    U=[[W.copy()for W in F]for F in S]
    for i,F in A.items():
        for h in range(3):m.add(U[i][h],F[h],x)
    return U
def contact_parameters(S,A,h):
    K=[i for i,F in A.items()if F[h]]
    D=[{j:sp.Poly(F[h].get(j,0)+A.get(i,[{},{},{}])[h].get(j,0)*t,t,domain=sp.QQ)for j in F[h].keys()|A.get(i,[{},{},{}])[h].keys()}for i,F in enumerate(S)]
    out=co.defaultdict(list);zero=sp.Poly(0,t,domain=sp.QQ)
    for i in K:
        for j in range(len(S)):
            if j in K and j<=i or i==j:continue
            F,G=D[i],D[j];d=None
            K0=sorted(F.keys()|G.keys())
            for a,b in it.combinations(K0,2):
                v=F.get(a,zero)*G.get(b,zero)-F.get(b,zero)*G.get(a,zero)
                if not v.is_zero:
                    d=v if d is None else d.gcd(v)
                    if d.degree()==0:break
            if d is None or d.degree()==0:continue
            for z in sp.polys.polytools.ground_roots(d,t):
                if z:out[Q(z)].append((i,j))
    return out
def main():
    H=json.loads(Path('FMM-A1276-nonlinear-pole-second-order-pilot-result.json').read_text())
    S=load('A1236/selected-two-pole-154-exact-seed.json')
    R=[]
    for E in H['data']:
        X={i:Q(v)for i,v in E['coordinates']}
        if qcoeff(S,X)[0] or qcoeff(S,X,degree=3)[0]:continue
        A=changed(S,X);D=[];allpoints=set()
        for h in range(3):
            M,I=quotient(S,A,h)
            if I:
                f=square(M,len(I));assert not f.is_zero and f.nth(0)
                V=[]
                for G,e in f.factor_list()[1]:
                    r=rankf(M,G)
                    V.append((str(G.as_expr()),e,r,len(I)))
                    if G.degree()==1:allpoints.add(Q(-G.nth(0)/G.nth(1)))
                    if r<len(I):print('EXACT PAIR DROP',E['j'],h,str(G.as_expr()),len(I)-r,flush=True)
            else:V=[]
            C=contact_parameters(S,A,h)
            allpoints|=C.keys()
            D.append(dict(axis=h,quotient=len(I),factors=V,contact_candidates={str(z):v for z,v in C.items()}))
        W=[]
        for z in sorted(allpoints):
            U=evalreal(S,A,z);m.brent(U)
            old=[len(envelope(S,h)[0])for h in range(3)]
            new=[len(envelope(U,h)[0])for h in range(3)]
            E0=[]
            for h in range(3):
                G,C,V=envelope(U,h);pv,K=dependencies(V,m.P)
                E0.append([len(V),len(pv)])
            W.append(dict(point=str(z),old=old,new=new,envelopes=E0))
            if any(k>r for k,r in E0):m.dump_tape(f'A1236/pole-line-{E["j"]}-at-{str(z).replace("/","_")}-grid-slack.json',U,W[-1].copy())
        R.append(dict(direction=E['j'],modes=D,points=W))
        print(E['j'],'support',E['support'],'details',D,'rational points',W,flush=True)
    with Path('FMM-A1277-exact-pole-lines-rankdrop-contact-result.json').open('x')as file:json.dump(R,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
