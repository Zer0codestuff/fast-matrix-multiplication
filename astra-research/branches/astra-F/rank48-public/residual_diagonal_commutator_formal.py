#!/usr/bin/env python3
"""Fast exact series and parameter tests for the reduced 64-variable commutator system."""
from residual_rationalize_algebraic_curve import *
from random import Random
def setup(name):
    R=json.loads((D/(name+'_residual_diagonal_pencil_commutators.json')).read_text())
    EE=[{int(k):F(x) for k,x in a.items()} for a in R['eqs']]
    SJ=[{j:e[i] for j,e in enumerate(EE) if i in e} for i in range(64)]
    P,K=elim(SJ,keep=True)
    assert len(P)==60 and len(K)==4
    JJ=json.loads((D/(name+'_residual_diagonal_pencil_curve_params.json')).read_text())['selected_trial_cols']
    # Select one live geometric parameter for each previously verified axial ray.
    Y=[]
    for I in itertools.product(*JJ):
        FJ=[{j:k.get(i,0) for j,k in enumerate(K) if k.get(i,0)} for i in I]
        if len(elim(FJ)[0])==4:Y.append(I)
    assert Y
    select=Y[0]
    Q=elim([{j:u.get(i,0) for j,i in enumerate(select) if u.get(i,0)} for u in K],True)[0]
    KK=[]
    for i in range(4):
        r,p=push({i:F(1)},Q);assert not r
        a={}
        for k,b in p.items():add(a,K[k],b)
        KK.append(a)
    for i,k in enumerate(KK):
        assert all(k.get(j,0)==(i==a) for a,j in enumerate(select))
    quad={}
    for i,e in enumerate(EE):
        for j,q in e.items():
            if j<64:continue
            u,v=R['quadratic_index'][str(j)]
            quad.setdefault((u,v),{})[i]=q
    print('chosen chart coords',select,'quadratic monomials',len(quad),'available axial-aligned choices',len(Y),flush=True)
    return (P,KK,SJ,select,quad),R
def series(S,vec,N):
    P,KK,SJ,select,quad=S
    seq=[{},direction(vec,KK)]
    for k in range(2,N+1):
        err={}
        for (u,v),q in quad.items():
            a=sum(seq[i].get(u,0)*seq[k-i].get(v,0) for i in range(1,k))
            if a:add(err,q,a)
        rem,y=push(err,P)
        if rem:
            print('nonliftable in reduced model order',k,'obstruction terms',len(rem),flush=True);break
        x=scaled(y,F(-1))
        for i,j in enumerate(select):add(x,KK[i],-x.get(j,0))
        assert lin_apply(SJ,x)==scaled(err,F(-1))
        seq.append(x)
    return seq
def check_curve(A,R):
    E=[{int(k):F(x) for k,x in e.items()} for e in R['eqs']]
    # A universal denominator D^2 clears all commutators.
    denoms={tuple(q) for p,q in A};md=sum(len(q)-1 for q in denoms);extra=max(0,max(len(p)-len(q) for p,q in A));dg=2*(md+extra)
    M=R['quadratic_index']
    k=0;t=0
    while k<=dg:
        t+=1;s=F(-t,t+5)
        if any(not peval(q,s) for q in denoms):continue
        X=[peval(p,s)/peval(q,s) for p,q in A]
        for e in E:
            r=F(0)
            for i,z in e.items():
                if i<64:r+=X[i]*z
                else:
                    a,b=M[str(i)];r+=X[a]*X[b]*z
            if r:return False,dg
        k+=1
    return True,dg
def main(name,N,ds):
    S,R=setup(name)
    for b in ds:
        seq=series(S,b,N)
        V=[[F(x.get(i,0)) for x in seq] for i in range(64)]
        N0=len(seq)-1
        print('direction',b,'precision',N0,flush=True)
        for t in range(3):
            par=None;W=V
            if t:
                F0=[i for i in range(64) if V[i][1] and pade(V[i],6,6) is None]
                h0=0
                for i in F0:
                    rel=find_relation(V[i],(1,6))
                    if not rel:continue
                    A=polynomial_shift([-u[0] for u in rel],V[i][0])
                    B=polynomial_shift([u[1] for u in rel],V[i][0])
                    if not B[0] or A[0]:continue
                    U=expand(A,B,N0)
                    if compose(V[i],U)!=[V[i][0],F(1)]+[F(0)]*(N0-1):continue
                    h0+=1
                    if h0<t:continue
                    W=[compose(w,U) for w in V]
                    par=(i,[str(x) for x in A],[str(x) for x in B]);break
                else:break
            A=[pade(w,maxd=(N0-5)//2,maxn=(N0-3)//2) for w in W]
            n=sum(q is not None for q in A)
            print('reconstructed',n,'of 64','param',par,flush=True)
            if n<64:continue
            valid,degree=check_curve(A,R);print('commutator identity',valid,'degree bound',degree,flush=True)
            if valid:
                fn=D/(name+'_diagonal_commutator_curve_'+'_'.join(map(str,b))+'.json')
                fn.write_text(json.dumps({'pade':[(list(map(str,p)),list(map(str,q))) for p,q in A],'direction':b,'param':par,'coordinates':S[3],'bound':degree},separators=(',',':'))+'\n')
                break
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]),[tuple(map(int,a.split(','))) for a in sys.argv[3:]])
