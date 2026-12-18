#!/usr/bin/env python3
"""Compute verified rational curves, via exact formal continuation and Padé reconstruction."""
from residual_formal_chart import *

def trim(A):
    while len(A)>1 and not A[-1]:A.pop()
    return A
def polyprod(A,B):
    C=[F(0)]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        if x:
            for j,y in enumerate(B):
                if y:C[i+j]+=x*y
    return trim(C)
def peval(A,x):
    r=F(0)
    for a in reversed(A):r=a+r*x
    return r
def pade(seq,maxd=4,maxn=5):
    n=len(seq)-1
    for s in range(maxd+maxn+1):
        for d in range(min(s,maxd)+1):
            h=s-d
            if h>maxn or h+d+2>n:continue
            R=[];bad=False
            for i in range(h+1,n+1):
                r=[seq[i-j] if i>=j else F(0) for j in range(1,d+1)]+[-seq[i]]
                for p,e in R:
                    if r[p]:
                        c=r[p];r=[a-c*b for a,b in zip(r,e)]
                z=next((k for k in range(d) if r[k]),None)
                if z is None:
                    if r[-1]:bad=True;break
                else:
                    v=r[z];R.append((z,[a/v for a in r]))
            if bad or len(R)!=d:continue
            B=[F(1)]+[F(0)]*d
            for j,r in reversed(R):B[j+1]=r[-1]-sum(r[k]*B[k+1] for k in range(d) if k!=j)
            B=trim(B)
            A=trim([sum(B[j]*seq[i-j] for j in range(min(i,len(B)-1)+1)) for i in range(h+1)])
            assert all(sum(B[j]*seq[i-j] for j in range(min(i,len(B)-1)+1))==(A[i] if i<len(A) else 0) for i in range(n+1))
            return A,B
def scalar_poly_factors(C,x):
    def coord(i):
        A,B=C[i];b=peval(B,x)
        if not b:raise ZeroDivisionError
        return peval(A,x)/b
    return [[[coord(24*k+8*m+i) for i in range(8)] for m in range(3)] for k in range(16)]
def verify_pade(C,D0):
    # Gather common denominators per coordinate from only distinct polynomials.
    # A universal denominator D^3 clears all products, because their axes can overlap.
    B={(F(1),)}
    for _,q in C:B.add(tuple(q))
    degD=sum(len(q)-1 for q in B)
    maxex=max([0]+[len(a)-len(b) for a,b in C])
    bound=3*(degD+maxex)
    k=0;i=0
    while k<=bound:
        i+=1;t=F((i+1)//2 if i%2 else -i//2)
        try:T=scalar_poly_factors(C,t)
        except ZeroDivisionError:continue
        if not check(T,D0):return False,bound
        k+=1
    return True,bound
def series(T,X,K=15,chart=None,d=None):
    J=J_of(T);P,_=elim(J,keep=True)
    N=[initialflat(T),X]
    if chart is not None and d is not None:
        Q=list(map(F,d))
        for k in range(2,1+max(map(sum,chart))):
            Y={}
            for u in powers(k):
                w=F(1)
                for q,v in zip(Q,u):w*=q**v
                if w:add(Y,chart.get(u,{}),w)
            N.append(Y)
    C=[split(v) for v in N]
    for k in range(len(N),K+1):
        err={}
        for i in range(k):
            for j in range(k-i+1):
                h=k-i-j
                if j>=k or h>=k:continue
                err_acc(C[i],C[j],C[h],err)
        R,X=push(err,P)
        if R:
            print('nonliftable order',k,'nonzero obstruction entries',len(R),flush=True);return N
        Y=scaled(X,F(-1));assert lin_apply(J,X)==err
        N.append(Y);C.append(split(Y))
        if k%4==0:print('at precision',k,flush=True)
    return N
def main(name,K,ds):
    D0,T,V=load(name)
    formal=D/(name+'_residual_formal_chart.json')
    H=json.loads(formal.read_text())['chart'] if formal.exists() else {}
    H={tuple(map(int,u.split(','))):{int(i):F(x,z) for i,x in X.items()} for u,(X,z) in H.items()}
    for d in ds:
        print('direction',d,flush=True)
        N=series(T,direction(d,V),K,chart=H,d=d)
        C=[pade([F(v.get(j,0)) for v in N],maxd=(len(N)-4)//2,maxn=(len(N)-2)//2) for j in range(384)]
        ok=sum(c is not None for c in C)
        print('reconstructed individual coordinates',ok,'of 384 precision',len(N)-1,flush=True)
        if ok!=384:continue
        valid,bound=verify_pade(C,D0)
        print('rational polynomial identity',valid,'degree bound',bound,flush=True)
        if not valid:continue
        stages=[]
        for t in sorted({F(a,b) for a in range(-60,61) for b in (1,2,3,4,5,7,8,9,16,27,32)}):
            try:Y=scalar_poly_factors(C,t)
            except ZeroDivisionError:continue
            A=coeff(Y)
            if A:
                stage=sum(w.denominator!=1 for w,r in A)
                stages.append((stage,t))
        stages.sort(key=lambda q:(q[0],max(abs(q[1].numerator),q[1].denominator)))
        print('verified minimum fractionality',stages[:6],flush=True)
        R={'direction':d,'order_newton':len(N)-1,'verification_degree_bound':bound,
          'pade':[(list(map(str,A)),list(map(str,B))) for A,B in C],
          'integrality_scan':[(a,str(b)) for a,b in stages]}
        (D/(name+'_residual_verified_rational_curve_'+'_'.join(map(str,d))+'.json')).write_text(json.dumps(R,separators=(',',':'))+'\n')
if __name__=='__main__':
    n=sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201'
    K=int(sys.argv[2]) if len(sys.argv)>2 else 16
    ds=[tuple(map(int,x.split(','))) for x in sys.argv[3:]] or (E+[(1,1,1,1),(1,-1,1,-1)])
    main(n,K,ds)
