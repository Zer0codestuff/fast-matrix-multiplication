"""Look for new rank-nine rational pair spaces using two independent secants."""
from collections import defaultdict, Counter
from itertools import product,combinations
from pathlib import Path
from fractions import Fraction as Q
import math,json,random
import numpy as np
from sympy import Matrix, Rational
from packet_18_saturated_segre_lifts import P,smith
from packet_18_fixedspan_pair_moves import B,AC,W,score,primitive
mod=65521

def f(a):return a.numerator*pow(a.denominator,-1,mod)%mod

def reduced(v,R):
    w=v.copy()
    for i,r in R.items():
        w=(w-w[i]*r)%mod
    return w

def echelon(A):
    R={}
    for v in A:
        w=reduced(v,R);k=np.flatnonzero(w)
        if len(k):
            j=int(k[0]);R[j]=w*pow(int(w[j]),-1,mod)%mod
    return R

def line(v):
    j=np.flatnonzero(v)
    if not len(j):return None
    d=pow(int(v[j[0]]),-1,mod)
    return tuple(int(q) for q in v*d%mod)

def exact_echelon(A):
    R={}
    for v in A:
        w=list(v)
        for i,r in R.items():
            a=w[i]
            if a:w=[x-a*y for x,y in zip(w,r)]
        if any(w):
            j=next(i for i,v in enumerate(w) if v);R[j]=[x/w[j] for x in w]
    return R

def exact_line(w,R):
    w=list(w)
    for i,v in R.items():
        a=w[i]
        if a:w=[x-a*y for x,y in zip(w,v)]
    if not any(w):return None
    g=next(q for q in w if q)
    return tuple(x/g for x in w)

def col2(A):
    R=echelon(A.T)
    if len(R)!=2:return None
    n,m=A.shape
    r=[next(i for i in range(m) if A[j,i]) for j in R] # unused
    for i,j in combinations(range(m),2):
        L=A[:,[i,j]]
        v=L[:,0];w=L[:,1]
        k=np.flatnonzero(v)
        if not len(k):continue
        k=int(k[0]);h=np.flatnonzero((v[k]*w-w[k]*v)%mod)
        if not len(h):continue
        h=int(h[0]);return i,j,k,h
    assert False

def mksplit(M,K,u,v):
    c,d,i,j=K
    L=M[:,[c,d]]
    D2=np.array([u,v],dtype=np.int64).T
    P2=L@D2%mod
    h=P2[[i,j],:]
    inv=np.array([[h[1,1],-h[0,1]],[-h[1,0],h[0,0]]],dtype=np.int64)*pow(int(h[0,0]*h[1,1]-h[0,1]*h[1,0]),-1,mod)%mod
    Q2=inv@M[[i,j],:]%mod
    assert np.array_equal(P2@Q2%mod,M)
    return np.outer(P2[:,0],Q2[0]).ravel()%mod

def eqsplit(M,K,u,v):
    c,d,i,j=K
    P2=M[:,[c,d]]*Matrix([u,v]).T
    J=P2[[i,j],:]
    Q2=J.inv()*M[[i,j],:]
    assert P2*Q2==M
    return [P2[:,k]*Q2[k,:] for k in range(2)]

def flat(M):return tuple(Q(a) for a in list(M))

def matprimitive(M):
    w,weight=primitive(flat(M))
    n,m=M.shape
    F=Matrix(n,m,w)
    assert F.rank()==1
    return tuple(Q(a) for a in list(F))

def run():
    Z=P.ZZ;T=np.transpose(Z,(1,2,0)).reshape(Z.shape[1],-1)
    w,E,C=smith(T.T.tolist());n,m=Z.shape[2],Z.shape[0]
    mats=[Matrix(n,m,x) for x in E]
    A=np.asarray(E,dtype=np.int64)%mod;S=echelon(A)
    exact_S=exact_echelon([[Q(v) for v in x] for x in E])
    K0=json.load(open('packet_18_exact_segre_locus_result.json'))['solutions']
    hh=np.array([[f(Q(a)) for a in x['exact_coefficients']] for x in K0],dtype=np.int64)
    HH=echelon(hh)
    inner=[matprimitive(sum((Q(q)*a for q,a in zip(x['exact_coefficients'],mats)),Matrix.zeros(n,m))) for x in K0]
    old=next(k for p in AC if (k:=line(reduced(np.array(p,dtype=np.int64).reshape(m,n).T.ravel()%mod,S))))
    info=json.load(open('packet_18_new_pairspan_rank2_result.json'))['verified_points']
    ops=[(a,b) for a,b in product(range(4),range(-3,4)) if math.gcd(a,b)==1 and (a or b==1)]
    ops=[(a,b) for a,b in combinations(ops,2) if a[0]*b[1]!=a[1]*b[0]]
    PTS=[]
    for p in info:
        # Keep high-diversity low-height points; counts refer to this rational sample only.
        X=sorted(p['rational_coefficients'],key=lambda x:sum(abs(Q(a).numerator)+Q(a).denominator for a in x))[:72]
        for c in X:
            d=np.array([f(Q(a)) for a in c],dtype=np.int64)
            hp=line(reduced(d,HH))
            if hp is None:continue
            M=(d@A%mod).reshape(n,m)
            K=col2(M)
            if K is not None:PTS.append((c,M,K,hp))

    old_pairs=[tuple(Q(int(v)) for v in np.asarray(y,dtype=np.int64).reshape(m,n).T.ravel()) for y in AC]
    old_ac=[Matrix(n,m,v) for v in old_pairs]
    def rem(w,R):
        w=list(w)
        for i,v in R.items():
            a=w[i]
            if a:w=[x-a*y for x,y in zip(w,v)]
        return w
    old_rem=[rem(p,exact_S) for p in old_pairs]
    Kold=next(exact_line(p,exact_S) for p in old_pairs if exact_line(p,exact_S))
    s0=next(i for i,v in enumerate(Kold) if v)
    X=[]
    old_coeffs=[]
    EQ=Matrix(E);_,pivot_cols=EQ.rref();RR=EQ[:,list(pivot_cols)].inv()
    def solve_linear(M):
        z=[Q(x) for x in (Matrix(1,n*m,list(M))[:,list(pivot_cols)]*RR)]
        assert sum((a*v for a,v in zip(z,mats)),Matrix.zeros(n,m))==M
        return z
    for i,j in combinations(range(len(AC)),2):
        a,b=old_rem[i][s0],old_rem[j][s0]
        if not (a and b):continue
        M=old_ac[i].applyfunc(lambda q:q*Rational(int(a.denominator),int(a.numerator)))-old_ac[j].applyfunc(lambda q:q*Rational(int(b.denominator),int(b.numerator)))
        if M.rank()!=2:continue
        X.append(M)
    X=list({tuple(M):M for M in X}.values())
    print('original ambient secants',len(X),flush=True)
    Y=[*X]
    # Rational rank-two pencil generated by ambient secants and true inner Segre points.
    for M in X:
        for v in [*X,*[Matrix(n,m,t) for t in inner]]:
            for s in (-2,-1,1,2,Q(1,2),Q(-1,2)):
                H=M+Rational(s)*v
                if H.rank()==2:Y.append(H)
    exact_idx=set(tuple(c) for c,_,_,_ in PTS)
    for M in Y:
        c=tuple(map(str,solve_linear(M)))
        if c in exact_idx:continue
        exact_idx.add(c)
        d=np.array([f(Q(a)) for a in c],dtype=np.int64)
        hp=line(reduced(d,HH))
        if hp is None:continue
        Q0=(d@A%mod).reshape(n,m)
        K=col2(Q0)
        if K is not None:PTS.append((c,Q0,K,hp))
    G=defaultdict(list)
    for i,(c,M,K,hp) in enumerate(PTS):
        for u,v in ops:
            L=mksplit(M,K,u,v)
            q=line(reduced(L,S))
            if q is not None:G[q].append((i,u,v,hp))
    out=[]
    print('sample',len(PTS),'bases_per_point',len(ops),'modular_extensions',len(G),flush=True)
    for q,R in G.items():
        if q!=old:continue
        if len({x[-1] for x in R})<2 and q!=old:continue
        F=defaultdict(set)
        for i,u,v,hp in R:
            c,_,K,_=PTS[i]
            Z0=sum((Q(a)*M for a,M in zip(c,mats)),Matrix.zeros(n,m))
            A0,A1=eqsplit(Z0,K,u,v)
            k=exact_line(flat(A0),exact_S)
            assert k and k==exact_line(flat(A1),exact_S)
            F[k].update([matprimitive(A0),matprimitive(A1)])
        if q==old:F[Kold].update(old_pairs)
        for k,N in F.items():
            L=list(dict.fromkeys([*inner,*sorted(N)]))
            if len(exact_echelon(L))!=9:continue
            H=[np.array([f(a) for a in t],dtype=np.int64) for t in L]
            rng=random.Random(80)
            best=None;winner=None
            for z in range(20):
                choose=list(range(len(L)))
                if z:rng.shuffle(choose)
                rows=[];RR={}
                for j in choose:
                    x=reduced(H[j],RR);h=np.flatnonzero(x)
                    if len(h):
                        i=int(h[0]);RR[i]=x*pow(int(x[i]),-1,mod)%mod;rows.append(j)
                        if len(rows)==9:break
                ids=list(RR)
                U=Matrix([[L[j][i] for i in ids] for j in rows]);V=Matrix(T[:,ids])*U.inv()/3
                assert V*Matrix([L[j] for j in rows])==Matrix(T)/3
                v=score([tuple(Q(x) for x in V[:,j]) for j in range(len(rows))])
                # score reports (dirty, deficit, forbidden denominators), prioritize admissibility
                if best is None or (v[-1],*v[:2])<(best[-1],*best[:2]):
                    best=v;winner=dict(AC=[list(map(str,L[j])) for j in rows],B=[[str(a) for a in V[:,j]] for j in range(V.shape[1])])
            row=dict(original_extension_mod=bool(q==old),source_secants=len(R),candidates=len(L),best=best,
                     direction=[str(x) for x in k],decomposition=winner,all_rankone_points=[[str(x) for x in p] for p in L])
            print({k:v for k,v in row.items() if k not in ('direction','decomposition')},flush=True)
            out.append(row)
    result=dict(sampled_rank_two_points=len(PTS),projective_basis_choices=len(ops),modular_extension_groups=len(G),
         candidate_spaces=out)
    Path('packet_18_original_pairspan_points_result.json').write_text(json.dumps(result,indent=2)+'\n')

if __name__=='__main__':run()
