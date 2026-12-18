"""Replace DPS201's punctured 2×2 six-block by other exact Strassen deletions."""
from fractions import Fraction as Q
from itertools import product, permutations, combinations
from collections import Counter
from pathlib import Path
import math,json
import numpy as np
from sympy import Matrix, Rational
from audit_F_DPS201_rank17_local_torus import setup
from invariant_gauge import norm

def qq(a):a=Q(a);return Rational(int(a.numerator),int(a.denominator))

def counts(T,n):
    R=[Q(0)]*n**3
    for A,B,C in T:
        for i,j,k in product(range(n),repeat=3):
            R[(i*n+j)*n+k]+=Q(A[i])*Q(B[j])*Q(C[k])
    return R

def standard():
    A=[[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]]
    B=[[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]]
    C=[[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]]
    return [[a,b,[c[0],c[2],c[1],c[3]]] for a,b,c in zip(A,B,C)]

def trankone(A):
    a=next(j for j in range(2) if any(A[:,j]))
    u=A[:,a]
    q=next(i for i in range(2) if u[i])
    v=A[q,:]/u[q]
    assert u*v==A
    return u,v

def trans(F,px):
    return [list(px[k].inv()*Matrix(2,2,V)*px[(k+1)%3]) for k,V in enumerate(F)]

def origin_scheme():
    S=standard()
    M=[Q(0)]*64
    for a,b,c in product(range(2),repeat=3):M[16*(2*a+b)+4*(2*b+c)+2*c+a]=1
    assert counts(S,4)==M
    M[0]=0
    O=[]
    for j,U in enumerate(S):
        H=list(map(lambda a:Matrix(2,2,a),U))
        if any(a.rank()!=1 for a in H) or (H[0]*H[1]*H[2]).trace()!=1:continue
        L=[trankone(a) for a in H]
        for scales in product((1,-1,2,Q(1,2)),repeat=3):
            E=[]
            for a in range(3):
                x=L[a][0];z=L[(a-1)%3][1];s=qq(scales[a])
                E.append(Matrix.hstack(x,Matrix([-z[1]*s,z[0]*s])))
            V=[trans(q,E) for i,q in enumerate(S) if i!=j]
            assert counts(V,4)==M
            for turn in range(3):
                for rev in (0,1):
                    R=[r[turn:]+r[:turn] for r in V]
                    if rev:
                        R=[[[a[0],a[2],a[1],a[3]] for a in r[::-1]] for r in R]
                    O.append((j,tuple(map(str,scales)),turn,rev,R))
    return O

def rnorm(t):
    Y=[];d=1
    for f in t:
        V=list(map(Q,f));c=math.lcm(*(x.denominator for x in V));d*=c
        Y.append([(i,int(x*c)) for i,x in enumerate(V) if x])
    return norm(Y,Q(1,d))

def same(a,b):
    if not any(a) or not any(b):return False
    i=next(i for i,x in enumerate(a) if x)
    return bool(b[i] and all(x*b[i]==y*a[i] for x,y in zip(a,b)))

def run():
    ind,coords,weights,W,F0,L=setup()
    # Find unique map from the seven support coordinates to punctured matrix multiplication.
    tar={(2*a+b,2*b+c,2*c+a) for a,b,c in product(range(2),repeat=3) if (a,b,c)!=(0,0,0)}
    P0=list(permutations(range(4)))
    candidates=[V for V in product(P0,repeat=3) if {(V[0][i],V[1][j],V[2][k]) for i,j,k,_ in L}==tar]
    assert len(candidates)==1
    V=candidates[0]
    sign=next(s for s in product((-1,1),repeat=12) if all(s[i]*s[4+j]*s[8+k]==int(c) for i,j,k,c in L))
    # Eigenbasis coefficients have fixed signs; compose exact Strassen deletions.
    M=[Q(0)]*512
    R0=counts([F0[j] for j in ind],8)
    F_int=[];out=[];hist=Counter();signatures=set();best=None;O=origin_scheme()
    for j,sc,cy,rv,C0 in O:
        QZ=[]
        for Z0 in C0:
            row=[]
            for k in range(3):
                v=[sign[4*k+r]*Z0[k][V[k][r]] for r in range(4)]
                row.append(list(map(Q,W[k]*Matrix(v))))
            QZ.append(row)
        U=[rnorm(t) for t in QZ]
        key=tuple(sorted((w,tuple(tuple(tuple(z) for z in f) for f in W)) for w,W in U))
        if key in signatures:continue
        signatures.add(key)
        assert counts(QZ,8)==R0
        nd=sum(w.denominator!=1 for w,g in U)
        contacts=[]
        for i in range(6):
            for h in range(17):
                if h in ind:continue
                for a in range(3):
                    if same(QZ[i][a],F0[h][a]):contacts.append((i,h,a))
        hist[(nd,len(contacts))]+=1
        if not nd:
            F_int.append(dict(removal=j,scales=sc,turn=cy,reversed=rv,external_contacts=contacts,
                              local_factors=[[[str(x) for x in f] for f in t] for t in QZ]))
        if contacts:
            S0=[*QZ,*[F0[j] for j in range(17) if j not in ind]]
            ranks=[Matrix([[a*b for a,b in product(t[k],t[(k+1)%3])] for t in S0]).rank() for k in range(3)]
            out.append(dict(removal=j,scales=sc,turn=cy,reversed=rv,contacts=contacts,pair_rank=ranks,noninteger_terms=nd))
    info=dict(local_isomorphism_permutations=V,local_isomorphism_signs=sign,affected=ind,
        variants_tried=len(O),distinct_local_schemes=len(signatures),hist={str(k):v for k,v in hist.items()},
        integer_variants=F_int,contact_variants=out)
    Path('audit_F_DPS201_punctured_strassen_result.json').write_text(json.dumps(info,indent=2)+'\n')
    print({k:v if k not in ('integer_variants','contact_variants') else len(v) for k,v in info.items()},flush=True)
if __name__=='__main__':run()
