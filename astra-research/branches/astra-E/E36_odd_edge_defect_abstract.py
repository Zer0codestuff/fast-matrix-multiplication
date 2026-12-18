"""Universal 21-variable cyclic tensor on the odd LITA edge and column-rebate pair."""
from fractions import Fraction as F
from itertools import product,combinations
from collections import Counter,defaultdict
from pathlib import Path
from random import Random
from time import perf_counter
from sympy import symbols,Poly,QQ
import json,sys
from five_cut_transport import HERE,ROOT,construct
from verify_odd_LITA_uniform_orbit_samples import trace
from edge_pair_collision_beam import canonical,delta,merge,exchanges,score
E=[tuple(int(i==j) for j in range(21)) for i in range(21)]
u,v,p,U,V,P,s,ell,Ell,t,n,w,W,q,Q,h,H,d0,d3,e0,e3=E
add=lambda *v:tuple(map(sum,zip(*v)))
neg=lambda v:tuple(-x for x in v)
scale=lambda a,v:tuple(a*x for x in v)
D=add(u,v,neg(U),neg(V));S=add(s,neg(D));K,L=add(p,u,v),add(P,U,V);T,N=add(n,D),add(t,D)
TR=((u,v,w),(add(neg(u),ell),s,t),(p,q,K),(add(neg(p),neg(Ell)),n,s),
    (U,V,W),(add(neg(U),Ell),S,T),(P,Q,L),(add(neg(P),neg(ell)),N,S),
    (d0,K,add(h,neg(ell))),(neg(d3),neg(u),add(h,u,v,neg(t),p,V,Ell)),
    (e0,L,add(H,neg(Ell))),(neg(e3),neg(U),add(H,U,V,neg(T),P,v,ell)))
CH={1:(0,S),3:(0,neg(S)),5:(0,s),7:(0,neg(s))}

def abstract(a=0):
    R=[]
    for i,T0 in enumerate(TR):
        q=list(T0)
        if a and i in CH:
            j,c=CH[i];q[j]=add(q[j],scale(a,c))
        for k in range(3):R.append((F(1),*q[k:]+q[:k]))
    return R

def physical(n,a0,b0):
    d=n//2;U0=construct.read_lita(ROOT/'.local/ref/lita_odd.py',odd=True);U0._check_dimension=lambda n:None;ctx=U0._Coordinates(n);view=U0._View(ctx);Y=view.entry;g=view.gamma;H0=view.half_sum;i=a0;j=b0
    a,b,c,d=(Y(k,i,j) for k in range(4));ap,bp,cp,dp=(Y(k,j,i) for k in range(4));ui,uj=Y(1,i,i)+g,Y(1,j,j)+g;li,lj=Y(2,i,i)+g,Y(2,j,j)+g
    basis=(-c-d,b+d,a+c,-cp-dp,bp+dp,ap+cp,b+cp-g,li,lj,bp+dp+a+c+lj+ui,ap+bp+c+d+li+uj,
           2*(dp+g-H0(3,i,j)),2*(d+g-H0(3,j,i)),2*(ap+g-H0(0,i,j)),2*(a+g-H0(0,j,i)),
           c+g,cp+g,ctx.defects[0][i],ctx.defects[3][i],ctx.defects[0][j],ctx.defects[3][j]);return U0,ctx,view,basis

def verify(n,a,b):
    U,ctx,V,F0=physical(n,a,b);Y=[];R=abstract();J=[]
    for X,T0 in trace(U,ctx.D):
        for g,A in zip(T0,X(ctx,(V,V,V)),strict=True):
            if g[0] in ('edge','column') and set(g[1])=={a,b}:Y.append(A);J.append(g)
    assert len(Y)==len(R)==36
    N=0
    for k,(g,E0,(w,*H0)) in enumerate(zip(J,Y,R)):
        for j,(A,V) in enumerate(zip(E0,H0)):
            C=U._sum(c*f for c,f in zip(V,F0) if c);assert C==A,(n,g,k,j,C,A);N+=len(set(A)|set(C))
    from sympy import Matrix
    I=sorted(set().union(*(p.keys() for p in F0)));M=[[v.get(i,0) for i in I] for v in F0];S=Matrix(M);r=S.rank();print('rank',r,'d',n//2,'factor checks',N,flush=True);return dict(n=n,source_pair=[a,b],span=r,factor_coefficient_checks=N)

def oneparam():
    t=symbols('a');T=abstract(0);Z=abstract(1);B=canonical(T);assert not delta(B,canonical(Z));assert not delta(B,canonical(abstract(2)))
    A=[[ (p,tuple(y-x for x,y in zip(p,q))) for p,q in zip(X[1:],Y[1:])] for X,Y in zip(T,Z)];F0=[]
    for i,h in combinations(range(len(T)),2):
        for j in range(3):
            (a,b),(c,d)=A[i][j],A[h][j];L=[]
            for k,l in combinations(range(21),2):
                M=a[k]*c[l]-a[l]*c[k];N=a[k]*d[l]+b[k]*c[l]-a[l]*d[k]-b[l]*c[k];P=b[k]*d[l]-b[l]*d[k]
                if M or N or P:L.append((M,N,P))
            if not L:continue
            M,N,P=L[0];q=Poly(M+N*t+P*t*t,t,domain=QQ);z=[F(int(x.p),int(x.q)) for x in q.ground_roots() if all(a+b*x+c*x*x==0 for a,b,c in L)]
            if z:F0.append((i,h,j,list(map(str,z))))
    return F0

def beam(W,depth):
    rng=Random(139871);T=canonical(abstract());B=[canonical(abstract(a)) for a in map(F,(0,1,-1,2,-2))];seen=set(B);stamp=perf_counter();D0=[]
    for h in range(depth):
        D=[];m=0
        for S in B:
            for U in exchanges(S):
                if U in seen:continue
                seen.add(U);m+=1;V=merge(U)
                if V is not None:
                    assert not delta(T,V);print('FOUND',len(V),'depth',h+1,'seconds',round(perf_counter()-stamp,1),flush=True);return dict(after=len(V),terms=[[str(w),*X] for w,*X in V],depth=h+1)
                D.append((score(U),rng.random(),U))
        D.sort(reverse=True);B=[T for _,_,T in D[:W]];D0.append(dict(depth=h+1,proposals=m,kept=len(B),strongest_score=D[0][0] if D else None));print(D0[-1],len(seen),'sec',round(perf_counter()-stamp,1),flush=True)
        if not B:break
    return dict(after=None,visited=len(seen),runs=D0)


def run(W,depth):
    H=[verify(n,2,3) for n in (17,23,33,47)];R=oneparam();print('special rational roots',R,flush=True);M=beam(W,depth)
    (HERE/'E36-odd-universal-edge-defect-abstract.json').write_text(json.dumps(dict(spans=H,hidden_curve_collision_roots=R,beam=M),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
