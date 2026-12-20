#!/usr/bin/env python3
"""Exact regression controls for residue penalties and rank-k regularization."""
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
import json
from verify import matmul,rank,commutant,rref

H=Path(__file__).resolve().parent

def diag(a):return [[u*int(i==j) for j in range(len(a))] for i,u in enumerate(a)]
def eye(n):return diag([1]*n)
def add(A,B,a=1,b=1):return [[a*u+b*v for u,v in zip(x,y)] for x,y in zip(A,B)]
def tr(A):return [list(u) for u in zip(*A)]
def det(A):
    T=[[Fraction(v) for v in u] for u in A];D=1;n=len(T)
    for k in range(n):
        i=next((i for i in range(k,n) if T[i][k]),None)
        if i is None:return 0
        if i!=k:T[i],T[k]=T[k],T[i];D=-D
        u=T[k][k];D*=u
        for i in range(k+1,n):
            v=T[i][k]/u
            if v:T[i]=[x-v*y for x,y in zip(T[i],T[k])]
    assert D.denominator==1
    return int(D)
def inv(A):
    n=len(A);T,I=rref([x+y for x,y in zip(A,eye(n))]);assert I==list(range(n))
    return [u[n:] for u in T]

def factors(n):
    n=abs(n);i=2;out=set()
    while i*i<=n:
        while n%i==0:out.add(i);n//=i
        i+=1
    if n>1:out.add(n)
    return out

def coranks(T,p):
    return [len(T[0])-rank(A,p) for A in T]

def deficit(X):
    x,y,z=X;return 2*(x+y+z)-2*min(2*z,x+y)

def companion(f):
    n=len(f)-1
    return [[int(i==j+1) if j+1<n else -f[i] for j in range(n)] for i in range(n)]

def zero(s):return [[0]*s for _ in range(s)]

def direct_sum(*L):
    sizes=[len(a) for a in L];bounds=[sum(sizes[:k]) for k in range(len(L)+1)]
    n=bounds[-1];out=zero(n)
    for A,i in zip(L,bounds):
        for j,k in product(range(len(A)),repeat=2):out[i+j][i+k]=A[j][k]
    return out

def perturb(T,M,seed):
    n=len(T[0]);k=max(coranks(T,None));rng=Random(seed)
    if not k:return T,k,zero(n)
    for _ in range(128):
        U=[[rng.randrange(-2,3) for _ in range(k)] for _ in range(n)]
        V=[[rng.randrange(-2,3) for _ in range(n)] for _ in range(k)]
        H=matmul(U,V)
        T1=[add(T[0],H),add(T[1],H),add(T[2],H,1,M+2)]
        if all(det(A) for A in T1):return T1,k,H
    raise AssertionError('regularization scout failed')

def raw_check(T,M,d,name):
    n=len(T[0]);T1,k,H=perturb(T,M,100+d+n)
    assert rank(H)<=k and add(T1[0],T1[1],2,M)==T1[2]
    primes=sorted(set([2,3,5,7,11,13,17,19]).union(*(factors(det(A)) for A in T+T1)))
    old=[coranks(T,p) for p in (None,*primes)]
    new=[coranks(T1,p) for p in (None,*primes)]
    assert all(max(v)<=max(u)+k for u,v in zip(old,new))
    D=max(deficit(u) for u in old);assert k<=D
    c=commutant([matmul(inv(T1[0]), T1[1])])
    a=max(max(v) for v in new)
    assert c<=max(Fraction(n*n,d),n*a)
    assert a<=D+k
    return dict(name=name,M=M,d=d,block_size=n,old_anchor_coranks=old[0],primitivity_loss_lower_bound=D,
                perturbation_rank=k,exact_commutant_dimension=c,max_regularized_residue_corank=a,
                prime_residue_checks=len(primes))

def main():
    F=json.loads((H/'clock17-s8-ordinary.json').read_text())
    Y0=companion(F['metadata']['polynomial'])
    cases=[]
    for name,X,Y in (
      ('good_simple_repeated',eye(8),direct_sum(Y0,Y0)),
      ('good_plus_bad_simple',eye(7),direct_sum(Y0,eye(3))),
      ('bad_high_Jordan_length',eye(7),[[int(i==j)+int(i==j-1) for j in range(7)] for i in range(7)]),
      ('fractional_repeated_bad_root',diag([3]*7),diag([2]*7)),
      ('mixed_singular_anchor',diag([0,1,1,0,1,1]),diag([1,0,1,1,0,1])),
      ('singular_Z_anchor',eye(6),diag([-2,-2,1,1,1,1])),
    ):
        if name=='singular_Z_anchor':X=diag([17,17,1,1,1,1])
        cases.append(raw_check([X,Y,add(X,Y,2,17)],17,4,name))
    R=Random(882)
    for i in range(20):
        n=2+i%4
        X=[[R.randrange(-2,3) for _ in range(n)] for _ in range(n)]
        Y=[[R.randrange(-2,3) for _ in range(n)] for _ in range(n)]
        cases.append(raw_check([X,Y,add(X,Y,2,17)],17,4,f'bounded_pencil_{i:02}'))
    O=dict(cases=cases,total_prime_residue_checks=sum(x['prime_residue_checks'] for x in cases),
           exact_commutant_ranks=len(cases),singular_anchors=sum(any(x['old_anchor_coranks']) for x in cases))
    (H/'robust-independent-audit.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
    print({k:v for k,v in O.items() if k!='cases'},flush=True)
if __name__=='__main__':main()
