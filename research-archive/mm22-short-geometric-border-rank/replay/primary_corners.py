#!/usr/bin/env python3
"""Exact ordered Laurent replay of two primary antecedents and their width-six composition."""
from collections import defaultdict, Counter
from fractions import Fraction
from itertools import product
from math import lcm

def torows(S):
    out=[]
    for s in S:
        out.append({(int(i),int(e)):Fraction(c) for i,e,c in [k.split(',') for k in s.split()]})
    return out
def fromoutputs(A,B,outputs):
    Cs=[{} for a in A]
    for ij,s in outputs.items():
        for k,e,c in [z.split(',') for z in s.split()]:
            Cs[int(k)-1][ij,int(e)]=Fraction(c)
    return list(zip(torows(A),torows(B),Cs))

# Smirnov, DOI 10.7868/S0044466915040171, original pp. 552–553.
# Format (2,4,2) with A_11 absent.
X11=fromoutputs([
 "12,-2,1 13,1,-7/25 22,-2,1 23,1,-1/50 24,0,1",
 "12,-2,1 22,-2,1/8 23,1,-1/50 24,0,1/8",
 "12,-2,1 13,1,-103/300 22,-2,1",
 "12,-2,-1 22,-2,1 23,1,1/50 24,0,1",
 "12,-2,1 13,1,1/50",
 "12,-2,-1/8 13,1,61/800 21,-2,1 22,-2,-1/8",
 "12,-2,1 13,1,3/100 14,0,1 22,-2,-1 24,0,-1",
 "12,-2,1 13,1,19/300 22,-2,-1",
 "12,-2,1 13,1,-29/100 14,0,1 22,-2,1 24,0,1",
 "12,-3,-5/16 21,-3,-5 22,-3,5/8",
 "21,-2,-1 23,1,1/30",
],[
 "22,4,-47/112 32,1,25/7 41,0,8/21 42,2,1",
 "22,4,8/7 32,1,3200/63 41,0,128/189",
 "12,4,1/8 21,2,1/3 22,4,25/16 31,-1,5/4 41,0,-1/3 42,2,-1",
 "32,1,-25/9 41,0,8/27",
 "21,2,1 31,-1,75/32 32,1,-75 41,0,-1",
 "31,-1,5 12,4,1",
 "22,4,-7/16 41,0,1/3",
 "21,2,1/3 31,-1,5/4 41,0,-1/3",
 "41,0,1/3 42,2,1",
 "31,0,1",
 "11,2,-1 31,-1,30",
],{
 11:"2,0,21/16 4,0,3 5,0,1 6,0,5/2 7,0,3 10,0,5/2",
 12:"1,-2,-1 2,-2,1/8 4,-2,-1 7,-2,-1 9,-2,1",
 21:"1,0,1/2 2,0,13/16 3,0,1/2 4,0,5/2 5,0,2/3 6,0,1 8,0,-5/2 10,0,-5 11,0,1",
 22:"1,-2,1 2,-2,-1 3,-2,1 4,-2,-1 5,-2,-2/3 6,-2,1 8,-2,1 10,-2,1",
})

# Alekseev–Smirnov, DOI 10.4213/spm47, Theorem 2, original pp. 139–140.
# Format (3,2,2) with A_32 absent.
X8=fromoutputs([
 "11,1,-1/2 21,0,-1/2 22,-1,1",
 "22,-1,1 31,-1,1/2",
 "11,1,1 12,0,1 21,0,-1/2 22,-1,-1",
 "11,1,1/2 12,0,-1 21,0,-1/2 22,-1,1",
 "11,1,-1 21,0,1 31,-1,-1",
 "21,0,1/2 22,-1,1",
 "12,0,-1 22,-1,1 31,-1,1/2",
 "21,0,1 31,-1,1",
],[
 "11,0,-1 12,0,1 21,1,1",
 "11,0,1 12,0,-1",
 "11,0,1 12,0,1 22,1,1",
 "11,0,1 12,0,1 21,1,-1",
 "11,0,1",
 "11,0,-1 12,0,1 22,1,1",
 "11,0,1 12,0,1",
 "12,0,1",
],{
 11:"1,-1,1 2,-1,1 4,-1,1 7,-1,-1 8,-1,1",
 12:"2,-1,1 3,-1,1 5,-1,1 6,-1,1 7,-1,1",
 21:"1,0,1 2,0,1 5,0,1/2 8,0,1/2",
 22:"2,0,1 6,0,1 5,0,1/2 8,0,1/2",
 31:"5,1,-1",
 32:"8,1,1",
})

def transpose(i):
    a,b=divmod(i,10);return 10*b+a
def transpose_factor(A):
    return {(transpose(i),e):v for (i,e),v in A.items()}
def rowmap(A,r):
    return {(10*r[i//10]+i%10,e):v for (i,e),v in A.items()}
def verify(X,shape,missing=None):
    coeff=defaultdict(Fraction); dd=1; raw_neg=0; raw=0
    for A,B,C in X:
        for i,j,k in product(A,B,C):
            exp=i[1]+j[1]+k[1]
            coeff[i[0],j[0],k[0],exp]+= A[i]*B[j]*C[k]
            raw+=1;raw_neg+=exp<0
        dd=lcm(dd,*(v.denominator for F in (A,B,C) for v in F.values()))
    m,n,p=shape
    natural={(10*i+k,10*k+j,10*i+j,0):1 for i in range(1,m+1) for k in range(1,n+1)
             for j in range(1,p+1) if 10*i+k!=missing}
    got={k:v for k,v in coeff.items() if v and k[-1]<=0}
    assert got==natural, ([(k,v) for k,v in got.items() if natural.get(k)!=v][:40],set(natural)-set(got))
    print(shape,len(X),'terms,',raw,'ordered contributions,',raw_neg,'raw negatives cancel,',len(natural),
          'constant tensor coefficients,',sum(bool(v) for k,v in coeff.items() if k[-1]>0),'positive residual coefficients, denominator lcm',dd)
    return dd
if __name__=='__main__':
    verify(X11,(2,4,2),11)
    verify(X8,(3,2,2),32)
    # tr(A B C)=tr(A^T C^T B^T). Long input and short rotation.
    X11t=[(transpose_factor(A),C,B) for A,B,C in X11]
    verify(X11t,(4,2,2),11)
    X19=X11t+[(rowmap(A,{1:5,2:6,3:1}),B,rowmap(C,{1:5,2:6,3:1})) for A,B,C in X8]
    d=verify(X19,(6,2,2))
    assert d==151200
