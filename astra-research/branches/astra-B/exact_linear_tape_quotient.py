"""Exact coefficient-space CSE on a live rational linear DAG, signs free."""
from fractions import Fraction as F
from e12_circuit import Tape
from complete_fmm_crop import rows
from evaluate_mod_fmm import live

def quotient(T,O,projective=False):
    V,_=live(T,O);F0=rows(T);Q=Tape(T.n);P={j+1:Q.atom(j)for j in range(T.n)};P[0]=Q.zero
    H={((j,F(1)),):(F(1),P[j+1])for j in range(T.n)};e=t=z=0
    def atom(j):return P[j]if j>=0 else -P[-j]
    for i in sorted(V):
        if i<=T.n:continue
        c,u,v=T.code[i];W=sorted(F0(i).items())
        if not W:P[i]=Q.zero;z+=1;continue
        f=W[0][1] if projective else F(1 if W[0][1]>0 else -1)
        k=tuple((j,w/f)for j,w in W)
        if k in H:
            h,N=H[k];P[i]=N*(f/h);e+=int(abs(f/h)==1);t+=int(abs(f/h)!=1)
        else:
            N=atom(u)+atom(v)if c=='A'else atom(u)*v
            P[i]=N;H[k]=(f,N)
    W=[atom(i).x for i in O];F1=rows(Q)
    assert all(F0(a)==F1(b)for a,b in zip(O,W,strict=True))
    return Q,W,dict(exact_aliases=e,scalar_aliases=t,exact_zero=z)
