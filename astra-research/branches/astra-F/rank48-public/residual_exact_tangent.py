#!/usr/bin/env python3
"""Exact characteristic-zero tangent spaces and quadratic obstruction of the 16-term residual."""
from pathlib import Path
from fractions import Fraction as F
import itertools,json,time,sys
D=Path(__file__).resolve().parent
from fractional_term_graph import primitive
from rank48_tangent_mod3 import packed,product,Fmod,rank3
from math import gcd,lcm

def add(A,B,c):
    for j,x in B.items():
        t=A.get(j,0)+c*x
        if t:A[j]=t
        else:A.pop(j,None)
def scaled(A,c):return {j:x*c for j,x in A.items()}
def elim(C,keep=False):
    P={};K=[]
    for i,c in enumerate(C):
        u={j:F(x) for j,x in c.items()};v={i:F(1)} if keep else None
        while u:
            k=max(u);h=u[k]
            if k not in P:
                P[k]=(scaled(u,1/h),scaled(v,1/h) if keep else None);break
            w,r=P[k];add(u,w,-h)
            if keep:add(v,r,-h)
        else:
            if keep:K.append(v)
    return P,K
def push(A,v=None):
    seen=A.copy();R={}
    for k in sorted(v,reverse=True):
        if k not in seen:continue
        w,h=v[k];s=seen[k];add(seen,w,-s);add(R,h,s)
    return seen,R
def emit(X):
    a=1
    for v in X.values():a=lcm(a,v.denominator)
    return {str(k):v.numerator*(a//v.denominator) for k,v in X.items()},a
def prod(T):
    d0,d1,d2=len(T[0]),len(T[1]),len(T[2]);xs=[[(i,x) for i,x in enumerate(r) if x] for r in T]
    return {(d1*i+j)*d2+k:x*y*z for (i,x),(j,y),(k,z) in itertools.product(*xs)}
def J_of(T):
    return [prod([f if m!=j else [int(k==i) for k in range(8)] for m,f in enumerate(t)]) for t in T for j in range(3) for i in range(8)]
def matrix_gauge(T):
    V=[]
    for j,t in enumerate(T):
        for m in (1,2):
            A={}
            for n,u in enumerate(t[0]):
                if u:A[24*j+n]=F(u)
            for n,u in enumerate(t[m]):
                if u:A[24*j+8*m+n]=F(-u)
            V.append(A)
    return V
def lin_apply(C,v):
    out={}
    for j,c in v.items():add(out,C[j],c)
    return out
def quadratic(T,dir):
    out={}
    for j,t in enumerate(T):
        d=[[dir.get(24*j+8*m+k,F(0)) for k in range(8)] for m in range(3)]
        for a,b in itertools.combinations(range(3),2):
            add(out,prod([d[m] if m in (a,b) else t[m] for m in range(3)]),F(1))
    return out
def cubic(T,dir):
    out={}
    for j,t in enumerate(T):
        d=[[dir.get(24*j+8*m+k,F(0)) for k in range(8)] for m in range(3)]
        add(out,prod(d),F(1))
    return out
def stabilizer(T0):
    # Residual tensor transformations from independent GL(8)^3, not ambient matrix isotopies.
    D=[];N=[]
    for m in range(3):
        for a,b in itertools.product(range(8),repeat=2):
            W={}
            for t,u in enumerate(T0):
                if u==0:continue
                q=[t//64,(t//8)%8,t%8]
                if q[m]==b:
                    q[m]=a;v=64*q[0]+8*q[1]+q[2];W[v]=F(u)
            D.append(W);N.append((m,a,b))
    P,K=elim(D,keep=True)
    return K,N
def stab_actions(T,K,N):
    A=[]
    for v in K:
        R={}
        for i,k in v.items():
            m,a,b=N[i]
            for j,t in enumerate(T):
                z=t[m][b]*k
                if z:
                    p=24*j+8*m+a;R[p]=R.get(p,0)+z
        A.append({i:x for i,x in R.items() if x})
    return A

def main(name):
    D0=json.loads((D/(name+'_residual_8cube.json')).read_text());T0=D0['residual']
    T=[[[F(v) for v in m] for m in t] for t in D0['residual_rational_rank16']]
    U=primitive(T);assert all(w==F(1,4) for w,t in U)
    T=[t for w,t in U]
    J=J_of(T);t=time.monotonic();P,K=elim(J,keep=True)
    assert all(not lin_apply(J,k) for k in K)
    print(name,'jacobian rank Q',len(P),'kernel',len(K),'seconds',time.monotonic()-t,flush=True)
    G=matrix_gauge(T);L,N=stabilizer(T0);S=stab_actions(T,L,N)
    assert all(not lin_apply(J,v) for v in G+S)
    gg,_=elim(G);aa,_=elim(S);rr,_=elim(G+S)
    base=list(G);N0=[]
    for v in K:
        if len(elim(base+[v])[0])>len(base):base.append(v);N0.append(v)
    print(name,'gauge',len(gg),'residual Lie stabilizer dim',len(L),'on terms',len(aa),'with gauge',len(rr),'non-gauge tangent dims',len(N0),flush=True)
    Q0=[quadratic(T,v) for v in N0]
    Q=[];labels=[]
    for a,v in enumerate(N0):
        Q.append(push(Q0[a],P)[0]);labels.append((a,a))
        for b,u in enumerate(N0[:a]):
            w=v.copy();add(w,u,F(1));x=quadratic(T,w);add(x,Q0[a],F(-1));add(x,Q0[b],F(-1))
            Q.append(push(x,P)[0]);labels.append((a,b))
    Qrank=len(elim(Q)[0]);print(name,'quadratic obstruction coefficient rank',Qrank,flush=True)
    result={'scheme':name,'jacobian_rank_exact_Q':len(P),'kernel_dim_exact_Q':len(K),'term_gauge_rank':len(gg),
          'residual_Lie_stabilizer_dim_exact_Q':len(L),'stabilizer_actions_rank':len(aa),'combined_trivial_actions_rank':len(rr),
          'non_gauge_tangent_dirs':[emit(v) for v in N0],'second_order_obstruction_rank':Qrank,
          'second_order_obstruction_coefficients':{str(k):emit(v) for k,v in zip(labels,Q)}}
    (D/(name+'_residual_exact_tangent.json')).write_text(json.dumps(result,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201')
