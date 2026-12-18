#!/usr/bin/env python3
"""Exact reparameterization t = rational function of a chart coordinate if its relation is linear in t."""
from residual_algebraic_curve_probe import *
from math import comb
def polynomial_shift(A,x):
    return trim([sum(a*comb(i,j)*x**(i-j) for i,a in enumerate(A) if i>=j) for j in range(len(A))])
def expand(A,B,n):
    assert B[0]
    R=[]
    for i in range(n+1):
        a=A[i] if i<len(A) else F(0)
        R.append((a-sum(B[j]*R[i-j] for j in range(1,min(i,len(B)-1)+1)))/B[0])
    return R
def compose(A,B): # B's shifted value vanishes at zero
    n=len(B)-1
    assert B[0]==0
    C=[F(0)]*(n+1)
    for a in reversed(A):
        C=polyprod(C,B)[:n+1]
        C[0]+=a
    return C+[F(0)]*(n+1-len(C))
def main(n,d,k):
    D0,T,V=load(n);X=direction(d,V)
    formal=D/(n+'_residual_formal_chart.json');H=json.loads(formal.read_text())['chart']
    H={tuple(map(int,u.split(','))):{int(i):F(x,z) for i,x in X.items()} for u,(X,z) in H.items()}
    key=n+'_residual_formal_univ_'+'_'.join(map(str,d))+'.json'
    if (D/key).exists() and json.loads((D/key).read_text())['order']>=k:
        N=[]
        W=[list(map(F,row[:k+1])) for row in json.loads((D/key).read_text())['variables']]
    else:
        N=series(T,X,k,chart=H,d=d)
        W=[[F(X.get(i,0)) for X in N] for i in range(384)]
        (D/key).write_text(json.dumps({'order':len(N)-1,'variables':[[str(x) for x in t] for t in W]},separators=(',',':'))+'\n')
    F0=[i for i in range(384) if pade(W[i],6,6) is None]
    for i in F0:
        if not W[i][1]:continue
        rel=find_relation(W[i],(1,5))
        if not rel:continue
        A=[-p[0] for p in rel];B=[p[1] for p in rel]
        A=polynomial_shift(A,W[i][0]);B=polynomial_shift(B,W[i][0])
        if not B[0] or A[0]:continue
        U=expand(A,B,k)
        if not U[1] or compose(W[i],U)!=[W[i][0],F(1)]+[F(0)]*(k-1):continue
        Y=[compose(S,U) for S in W]
        C=[pade(S,maxd=(k-5)//2,maxn=(k-3)//2) for S in Y]
        ok=sum(c is not None for c in C)
        print(d,'reparam coordinate',i,'base',str(W[i][0]),'relation',[[str(x) for x in p] for p in rel],'pade good',ok,flush=True)
        if ok!=384:continue
        valid,bound=verify_pade(C,D0)
        print('exact identity',valid,'degree bound',bound,flush=True)
        if not valid:continue
        stages=[]
        for t in sorted({F(a,b) for a in range(-80,81) for b in (1,2,3,4,5,7,8,9,16,27,32)}):
            try:Y=scalar_poly_factors(C,t)
            except ZeroDivisionError:continue
            R=coeff(Y)
            if R:
                stage=sum(w.denominator!=1 for w,r in R)
                stages.append((stage,t))
        stages.sort(key=lambda q:(q[0],max(abs(q[1].numerator),q[1].denominator)))
        print('verified minimum fractionality',stages[:6],flush=True)
        R={'direction':d,'order_newton':k,'reparam_coord':i,'original_parameter_A':list(map(str,A)),
          'original_parameter_B':list(map(str,B)),'verification_degree_bound':bound,
          'pade':[(list(map(str,A)),list(map(str,B))) for A,B in C],
          'integrality_scan':[(a,str(b)) for a,b in stages]}
        (D/(n+'_residual_verified_rational_curve_'+'_'.join(map(str,d))+'.json')).write_text(json.dumps(R,separators=(',',':'))+'\n')
        break
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201',tuple(map(int,sys.argv[2].split(','))) if len(sys.argv)>2 else (1,0,0,0),int(sys.argv[3]) if len(sys.argv)>3 else 22)
