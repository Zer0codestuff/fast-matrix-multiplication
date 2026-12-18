#!/usr/bin/env python3
"""Exact mixed analytic continuations based on normalized C-ratio chart, with rational reconstruction."""
from residual_rationalize_algebraic_curve import *
from random import Random
from math import gcd
from residual_curve_group_composition import BY_GROUP,GROUPS
AN={2:(4,0),4:(5,4),7:(1,5),12:(0,2)}
POINTS=[24*i+16+AN[i][0] for i in AN]
def rr(M):
    n=len(M)
    X=[[F(v) for v in m]+[F(i==j) for j in range(n)] for i,m in enumerate(M)]
    for i in range(n):
        k=next(k for k in range(i,n) if X[k][i])
        X[i],X[k]=X[k],X[i];x=X[i][i];X[i]=[v/x for v in X[i]]
        for k in range(n):
            if k!=i and (x:=X[k][i]):
                X[k]=[a-x*b for a,b in zip(X[k],X[i])]
    return [v[n:] for v in X]
def setup(name,g=-1,s=F(0)):
    D0,T0,V0=load(name)
    if g>=0:
        data=json.loads((D/(name+'_residual_verified_rational_curve_'+BY_GROUP[g]+'.json')).read_text())
        CC=[(list(map(F,a)),list(map(F,b))) for a,b in data['pade']]
        T=scalar_poly_factors(CC,s)
    else:T=T0
    anchors=[]
    for i,row in enumerate(T):
        a=next(j for j in sorted(range(8),key=lambda j:(abs(T0[i][0][j]),j)) if T0[i][0][j] and row[0][j])
        c=AN[i][1] if i in AN else next(j for j in sorted(range(8),key=lambda j:(abs(T0[i][2][j]),j)) if T0[i][2][j] and row[2][j])
        assert row[2][c]
        aa=F(T0[i][0][a])/row[0][a];bb=F(T0[i][2][c])/row[2][c]
        T[i]=[[F(x)*h for x in f] for h,f in zip((aa,1/(aa*bb),bb),row)]
        anchors.extend((24*i+a,24*i+16+c))
    J=J_of(T);J0=[{} if i in anchors else u for i,u in enumerate(J)]
    P,K=elim(J0,keep=True)
    K=[u for u in K if not set(u).intersection(anchors)]
    print('base curve group',g,'param',s,'exact Jacobian rank',len(P),'normalized tangent',len(K),flush=True)
    if len(K)!=4:return None,D0,T
    assert len(P)==348 and all(not lin_apply(J,u) for u in K)
    inv=rr([[u.get(p,0) for u in K] for p in POINTS])
    V=[]
    for m in range(4):
        Y={}
        for i,k in enumerate(K):add(Y,k,inv[i][m])
        assert all(Y.get(p,0)==int(j==m) for j,p in enumerate(POINTS))
        V.append(Y)
    return (P,J,V),D0,T
def sseries(T,PJ,d,K):
    P,J,V=PJ;N=[initialflat(T),direction(d,V)];C=list(map(split,N))
    for k in range(2,K+1):
        err={}
        for i in range(k):
            for j in range(k-i+1):
                h=k-i-j
                if j>=k or h>=k:continue
                err_acc(C[i],C[j],C[h],err)
        R,X=push(err,P)
        if R:
            print('nonliftable order',k,'nonzero obstruction entries',len(R),flush=True);return N
        Y=scaled(X,F(-1))
        for j,p in enumerate(POINTS):add(Y,V[j],-Y.get(p,0))
        assert lin_apply(J,Y)==scaled(err,F(-1)) and all(Y.get(p,0)==0 for p in POINTS)
        N.append(Y);C.append(split(Y))
        if k%4==0:print('at precision',k,flush=True)
    return N
def find_curve(W,D0,path,k):
    pool=[W]
    pars=[None]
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
        pool.append([compose(S,U) for S in W]);pars.append((i,list(map(str,A)),list(map(str,B))))
        if len(pool)>=4:break
    for A,par in zip(pool,pars):
        C=[pade(S,maxd=(k-5)//2,maxn=(k-3)//2) for S in A]
        ok=sum(c is not None for c in C)
        print('param switch',par,'pade coordinates',ok,'of 384',flush=True)
        if ok!=384:continue
        valid,bound=verify_pade(C,D0)
        if not valid:
            print('identity rejected','degree bound',bound,flush=True);continue
        stages=[]
        for t in sorted({F(a,b) for a in range(-48,49) for b in (1,2,3,4,5,7,8,9,16,27,32)}):
            try:Y=scalar_poly_factors(C,t)
            except ZeroDivisionError:continue
            R=coeff(Y)
            if R:
                stage=sum(w.denominator!=1 for w,r in R)
                stages.append((stage,t))
        stages.sort(key=lambda q:(q[0],max(abs(q[1].numerator),q[1].denominator)))
        print('VERIFIED exact mixed curve','degree bound',bound,'minimum fractionality',stages[:6],flush=True)
        r={'reparametrization':par,'pade':[(list(map(str,A)),list(map(str,B))) for A,B in C],
           'verification_degree_bound':bound,'integrality_scan':[(a,str(b)) for a,b in stages]}
        path.write_text(json.dumps(r,separators=(',',':'))+'\n')
def main(name,g,s,d,k):
    PJ,D0,T=setup(name,g,s)
    if PJ is None:return
    N=sseries(T,PJ,d,k)
    W=[[F(X.get(i,0)) for X in N] for i in range(384)]
    tag=name+'_normalized_C_mixed_'+str(g)+'_'+str(s).replace('/','-')+'_'+'_'.join(map(str,d))
    (D/(tag+'_formal.json')).write_text(json.dumps({'order':len(N)-1,'variables':[[str(a) for a in w] for w in W]},separators=(',',':'))+'\n')
    find_curve(W,D0,D/(tag+'_verified.json'),len(N)-1)
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]),F(sys.argv[3]),tuple(map(int,sys.argv[4].split(','))),int(sys.argv[5]))
