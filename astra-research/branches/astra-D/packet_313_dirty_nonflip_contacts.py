"""Global contact census and all Z[1/3] specializations of the atom11 curve."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product,combinations
from collections import Counter,defaultdict
import json
import sympy as sp
from packet_313_dirty_nonflip_family import pull,sc,score,rts
from audit_F_DPS201_reparam_local_diagonal import K,u,x,ff,zero,one
from verify_tensor import read

def val3(a):
    assert a
    z=0
    while a%3==0:z+=1;a//=3
    return z
def unit3(w):
    if not w:return None
    a,b=abs(w.numerator),w.denominator
    va,vb=val3(a),val3(b)
    if a==3**va and b==3**vb:return va-vb
    return None

def common_zero(v):
    J=None
    for a in v:
        if not a:continue
        J=a.numer if J is None else J.gcd(a.numer)
        if not J.degree():return set()
    return None if J is None else rts(J)
def affine(r):
    D=None
    for v in r:
        if v:D=v.denom if D is None else D.lcm(v.denom)
    W=[v*K(D) for v in r]
    assert all(w.denom.degree()==0 for w in W if w)
    p=None
    for w in W:
        if w:p=w.numer if p is None else p.gcd(w.numer)
    V=[w/K(p) for w in W]
    assert all(max(v.numer.degree(),v.denom.degree())<=1 for v in V if v)
    return {i:v for i,v in enumerate(V) if v}
def contact(A,B):
    idx=sorted(A.keys()|B.keys())
    # If two nonzero factors have identical projective values they share the
    # same support there. Compare against one nonzero generic pivot and then
    # all minors if that pivot vanishes simultaneously.
    j=next(iter(A));a=A[j];b=B.get(j,zero)
    candidates=common_zero(a*B.get(i,zero)-b*A.get(i,zero) for i in idx if i!=j)
    if candidates is None:return None
    out=[]
    for z in candidates:
        zz=K.domain.convert(Q(z))
        X={i:Q(str(v.numer.evaluate(0,zz)/v.denom.evaluate(0,zz))) for i,v in A.items()}
        Y={i:Q(str(v.numer.evaluate(0,zz)/v.denom.evaluate(0,zz))) for i,v in B.items()}
        i0=next((i for i,f in X.items() if f),None)
        if i0 is None or not Y.get(i0,0):continue
        if all(X.get(i,0)*Y[i0]==Y.get(i,0)*X[i0] for i in idx):out.append(z)
    return set(out)

def main():
    H,A,nz=pull()
    s,u0=sp.symbols('s u')
    allout=[];up={};down={}
    for j,T in zip(H['support'],A):
        C=[list(set(v for v in z if v)) for z in T]
        W={sp.Poly(sp.cancel(3*s*(a*b*c).as_expr().subs(u0,2*(s-1))),s,domain=sp.ZZ) for a,b,c in product(*C)}
        # Laurent expansion has support -1,0,1 and integer coefficients after scaling by 3.
        assert all(w.degree()<=2 for w in W)
        mi=min(min(t[0] for t,v in w.terms()) for w in W)-1
        ma=max(w.degree() for w in W)-1
        witness_lo=next(w.as_expr() for w in W if w.nth(mi+1)%3)
        witness_hi=next(w.as_expr() for w in W if w.nth(ma+1)%3)
        up[j]=mi;down[j]=ma
        allout.append(dict(term=j,lo=mi,hi=ma,witness_low=str(witness_lo),witness_high=str(witness_hi),count=len(W)))
    C0=[set(v for v in A[j][0] if v) for j in range(len(A))]
    C1=[set(v for v in A[j][1] if v) for j in range(len(A))]
    C2=[set(v for v in A[j][2] if v) for j in range(len(A))]
    def cert(i,a):
        w=ff(a.subs(s,1+u0/2))
        return next((str(t) for t in product(C0[i],C1[i],C2[i]) if t[0]*t[1]*t[2]==w),None)
    w0=cert(H['support'].index(47),s/3)
    w1=cert(H['support'].index(291),1/s)
    assert w0 and w1
    print('Z[1/3] iff s=+-3^k with denominator exponents: k>0: 1-k*lo; k<0: 1-k*hi',up,down,flush=True)
    for k in [-5,-1,1,7]:
        for sg in (-1,1):
            t=2*(sg*Q(3)**k-1);Q0=sc(A,t)
            _,S=score(Q0)
            assert all(D==1 for p,D in S)
            assert [p for p,D in S]==[1-k*(up[j] if k>0 else down[j]) for j in H['support']]
    shape,Ts,_,_,sha=read(Path('FMM-D13-313-35-dirty-scheme.json'))
    V0={j:[affine(v) for v in T] for j,T in zip(H['support'],A)}
    d=tuple(shape[k]*shape[(k+1)%3] for k in range(3))
    V={i:V0[i] if i in V0 else [{j:K(Q(a)) for j,a in f} for f in T[1:]] for i,T in enumerate(Ts)}
    C=set(H['support']);sing=defaultdict(list);perm=[]
    for i in sorted(C):
        for j in range(len(V)):
            if j==i or (j in C and j<i):continue
            for k in range(3):
                X,Y=V[i][k],V[j][k]
                if not any(w.numer.degree()>0 for w in (*X.values(),*Y.values())):continue
                q=contact(X,Y)
                if q is None:perm.append([i,j,k]);continue
                for z in q:sing[z].append([i,j,k])
    out=[]
    for z,N in sorted(sing.items()):
        s0=1+z/2
        k=unit3(s0)
        t=sc(A,z)
        out.append(dict(parameter=str(z),s=str(s0),s_unit_three=(k is not None),valuation=k,contact=N,weights=score(t)[0] if t else None))
        print(out[-1],flush=True)
    D=dict(sha=sha,exact_ring_characterization='s=1+t/2 is ±3^k',necessity_terms=[47,291],necessity_factors=[w0,w1],
           laurent_certificates=allout,k_zero_replay={str(t):score(sc(A,t))[0] for t in [0,-4]},permanent_contacts=perm,finite_contacts=out)
    Path('packet_313_dirty_nonflip_contacts_result.json').write_text(json.dumps(D,indent=2)+'\n')
if __name__=='__main__':main()
