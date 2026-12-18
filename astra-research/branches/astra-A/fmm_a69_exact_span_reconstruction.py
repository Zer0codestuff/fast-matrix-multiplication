"""Audit dependent modular envelope columns by sparse rational reconstruction."""
from fmm_a66_interleaved_envelopes import *
from math import isqrt,gcd
from fmm_a53_principal_partition_floor import addmap

def reconstruct(a,m):
    a%=m
    if not a:return F(0)
    B=isqrt(m//2);r,s=m,a;u,v=0,1
    while abs(s)>B:
       q=r//s;r,s=s,r-q*s;u,v=v,u-q*v
    if not v or abs(v)>B or gcd(s,v)!=1 or (a*v-s)%m:return
    return F(s,v)

def verify(y,S,y0,mod):
    coeff={}
    for i,a0 in y0.items():
       x=reconstruct(a0,mod)
       if x is None:return
       if x:coeff[i]=x
    R=dict(y)
    for i,a0 in coeff.items():addmap(R,S[i],-a0)
    return coeff if not R else None

def reduceprime(K,z,p):
    return K.reduce({i:int(x)%p for i,x in z.items() if int(x)%p},trace=True)

def append(K,z,j,p):
    x,c=K.reduce({i:int(v)%p for i,v in z.items() if int(v)%p},{j:1},trace=True)
    if not x:return False
    r=min(x);x0=pow(x[r],-1,p)
    K.hist[r]=({i:u*x0%p for i,u in x.items()},{i:u*x0%p for i,u in c.items()})
    return True

def choose(base,extra,prime_bases):
    P0,P1=65521,65537
    A=Elim([],P0);A.hist=prime_bases[0].hist.copy()
    B=Elim([],P1);B.hist=prime_bases[1].hist.copy()
    S=list(base);selected=[];witness=[]
    for j,z in enumerate(extra):
       r0,w0=reduceprime(A,z,P0)
       r1,w1=reduceprime(B,z,P1)
       if r0 and r1:
          assert append(A,z,len(S),P0) and append(B,z,len(S),P1)
          S.append(z);selected.append(z);continue
       if r0 or r1:return None,dict(unresolved_finite_field_rank_mismatch=j)
       a0={i:-x%P0 for i,x in w0.items()}
       q=verify(z,S,a0,P0)
       if q is None:
          a1={i:-x%P1 for i,x in w1.items()}
          MM={i:(a0.get(i,0)+P0*((a1.get(i,0)-a0.get(i,0))*pow(P0,-1,P1)%P1)) for i in a0.keys()|a1.keys()}
          q=verify(z,S,MM,P0*P1)
       if q is None:return None,dict(unresolved_exact_reconstruction=j)
       witness.append(dict(extra_index=j,coordinates=[(i,str(z)) for i,z in sorted(q.items())]))
    return selected,dict(exact_dependency_witnesses=witness)
