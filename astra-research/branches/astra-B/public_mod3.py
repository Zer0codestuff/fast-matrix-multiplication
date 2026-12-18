"""Specialized characteristic-three reduction; not comparable over Q."""
from pathlib import Path
import itertools,json
from slp_tools import parse,prune,transpose,fmt,info,F

def mod(a):return a%3

def add(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def mul(a,s):return tuple((x*s)%3 for x in a)
def canon(a):return mul(a,-1) if next((x for x in a if x),0)==2 else a

def realize(D):
 n=D['nin'];V=[tuple(int(i==j) for j in range(n)) for i in range(n)];N=list(D['nodes'][:n]);M={x:(i,1) for i,x in enumerate(V)};idx=[(i,1) for i in range(n)]
 def ali(i,c):return i,1 if c%3==1 else -1
 for op,a,b in D['nodes'][n:]:
    if op=='sca':
        c=b.numerator*pow(b.denominator,-1,3)%3;assert c
        i,s=idx[a];idx.append(ali(i,s*c) if i is not None else (None,1));continue
    i,s0=idx[a[0]];j,s1=idx[b[0]];s=s0*a[1];t=s1*b[1];assert s.denominator==t.denominator==1
    if i is None or j is None:
        idx.append(ali(j,t) if i is None and j is not None else ali(i,s) if j is None and i is not None else (None,1));continue
    a0=mul(V[i],s);b0=mul(V[j],t);z=add(a0,b0);g=canon(z)
    if not any(z):idx.append((None,1));continue
    r=1 if z==g else -1
    if g in M:
        k,sg=M[g];idx.append((k,sg*r));continue
    J=len(V);V.append(z);N.append(('add',(i,F(s)),(j,F(t))));M[g]=(J,r);idx.append((J,1))
 O=[]
 for i,s in D['outputs']:
    j,c=idx[i];assert j is not None;O.append(ali(j,s*c))
 return prune(dict(nin=n,nodes=N,outputs=O)),[mul(V[j],s) for j,s in O]

def check(A,B,P):
 T={}
 for a,b,p in zip(A,B,P,strict=True):
    for i,x in enumerate(a):
        if not x:continue
        for j,y in enumerate(b):
            if not y:continue
            for k,z in enumerate(p):
                if z:T[i,j,k]=(T.get((i,j,k),0)+x*y*z)%3
 expected={(4*i+k,4*k+j,4*i+j):1 for i,j,k in itertools.product(range(4),repeat=3)}
 assert {k:v for k,v in T.items() if v}==expected

if __name__=='__main__':
 D=[parse(f,16,48) for f in ('sources/201_L.slp','sources/201_R.slp','201-Pt.slp')]
 A,B,C=[realize(x) for x in D];check(A[1],B[1],C[1]);
 P=transpose(C[0]);Q=[A[0],B[0],P];X={k:info(M) for k,M in zip(('L','R','P'),Q)}
 out=dict(field=3,rank=48,slot_costs=X,linear=sum(sum(M.values()) for M in X.values()),all_4096_coefficients=True)
 for k,M in zip(('L','R','P','Pt'),Q+[C[0]]):Path(f'PUBLIC-MOD3-{k}.slp').write_text(fmt(M))
 Path('PUBLIC-MOD3.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
