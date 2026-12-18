#!/usr/bin/env python3
"""Modular tangent-rank certificates for rational 48-product schemes and the rank16 residuals."""
from fractions import Fraction
from pathlib import Path
import sys,json,time,itertools
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent))
from integer_flip_walk import rank3
from lift_core import bits
from audit_integrality import read_sms,transpose
from math import gcd,lcm

def Fmod(x,p=3):return (x.numerator*pow(x.denominator,-1,p))%p
def one_hot(n,j):return [int(i==j) for i in range(n)]
def packed(seq):
    a=b=0
    for i,x in enumerate(seq):
        if x%3==1:a|=1<<i
        elif x%3==2:b|=1<<i
    return a,b
def product(t,d):
    d0,d1,d2=d
    seq=[[(i,x) for i,x in enumerate(f) if x] for f in t]
    a=b=0
    for (i,x),(j,y),(k,z) in itertools.product(*seq):
        h=(d1*i+j)*d2+k
        u=x*y*z%3
        if u==1:a|=1<<h
        elif u==2:b|=1<<h
    return a,b
def trit_add(a,b,u,v):
    return ((a&~(u|v))|(u&~(a|b))|(b&v),(b&~(u|v))|(v&~(a|b))|(a&u))
def gauges(T,d,related):
    G=[];r=len(T);n=sum(d)
    zero=[[0]*n for _ in T]
    def fresh():return [v.copy() for v in zero]
    def setcol(Z):G.append(packed(itertools.chain(*Z)))
    start=[0,d[0],d[0]+d[1]]
    for i,t in enumerate(T):
        for j in (1,2):
            Z=fresh()
            for k,v in enumerate(t[0]):Z[i][k]=v
            for k,v in enumerate(t[j]):Z[i][start[j]+k]=-v
            setcol(Z)
    if related:
        assert d==(16,16,16)
        for m in range(3):
            previous=(m+2)%3
            for a,b in itertools.product(range(4),repeat=2):
                Z=fresh()
                for i,t in enumerate(T):
                    for j in range(4):
                        Z[i][start[m]+4*a+j]=t[m][4*b+j]
                        Z[i][start[previous]+4*j+b]=-t[previous][4*j+a]
                setcol(Z)
    return G
def J_cols(T,d):
    return [product([f if m!=j else one_hot(d[m],i) for m,f in enumerate(t)],d)
            for t in T for j in range(3) for i in range(d[j])]
def report(name,T,d,related):
    U=[[[Fmod(x) for x in f] for f in r] for r in T]
    J=J_cols(U,d);G=gauges(U,d,related)
    for a,b in G:
        v=w=0
        for i in bits(a):
            p,q=J[i];v,w=trit_add(v,w,p,q)
        for i in bits(b):
            p,q=J[i];v,w=trit_add(v,w,q,p)
        assert not(v|w)
    j=rank3(J);g=rank3(G);E=len(J)-j
    out={'variant':name,'prime':3,'derivative_columns':len(J),'tangent_rank_mod3':j,'kernel_dim_mod3':E,'explicit_gauge_rank_mod3':g,'extra_possible_tangent_dim_upper':E-g}
    print(out,flush=True)
    return out
if __name__=='__main__':
    out=[]
    for n in sys.argv[1:] or ['4x4x4_48_201','4x4x4_48_canonical','4x4x4_48_rational','4x4x4_48_accurate_261']:
        L,R,P=[read_sms(D/(n+'_'+s+'.sms')) for s in 'LRP']
        T=[[L[i],R[i],transpose([P[j][i] for j in range(16)])] for i in range(48)]
        out.append(report(n,T,(16,16,16),True))
        p=D/(n+'_residual_8cube.json')
        if p.exists():
            W=[[[Fraction(v) for v in m] for m in t] for t in json.loads(p.read_text())['residual_rational_rank16']]
            out.append(report(n+'_residual',W,(8,8,8),False))
    (D/'published_rank48_and_residual_tangent_certificates.json').write_text(json.dumps(out,indent=2)+'\n')
