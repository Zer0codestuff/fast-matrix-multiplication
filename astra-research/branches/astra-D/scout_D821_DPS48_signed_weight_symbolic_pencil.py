#!/usr/bin/env python3
"""Exact charpolys of group-constant weighted signed DPS48 Gram pencils."""
from verify_D818_DPS48_signed_forward_error import *
from flint import fmpz_mat, fmpq_mat
import sympy as sp

def int_M(R):
 D=lcm(*(x.denominator for v in R for x in v))
 return D,[[int(x*D)for x in row]for row in R]
def fit(vals,t):
 from functools import reduce
 C=[]; z=sp.Integer(1)
 for i in range(len(vals)):
    C.append(vals[0]);vals=[b-a for a,b in zip(vals,vals[1:])]
 p=sp.Integer(0);Z=sp.Integer(1)
 for i in range(len(C)):
    p+=C[i]*Z
    Z=Z*(t-i)/(i+1)
 return sp.expand(p)
def calc(B0,B1,num):
 D,B0=int_M(B0);E,B1=int_M(B1)
 C=lcm(D,E);B0=[[a*(C//D)for a in x]for x in B0];B1=[[a*(C//E)for a in x]for x in B1]
 n=len(B0);t,l=sp.symbols('t l')
 V=[]
 M=[[a for a in x]for x in B0]
 for i in range(num+1):
    p=fmpz_mat(M).charpoly()
    row=list(map(int,p.coeffs()));assert len(row)==n+1
    V.append(row)
    M=[[a+b for a,b in zip(x,y)]for x,y in zip(M,B1)]
 f=0
 for i in range(n+1):
    f+=fit([v[i]for v in V],t)*(C*l)**i
 # independent validation at a point outside interpolation
 rr=num+3
 pp=fmpz_mat([[a+rr*b for a,b in zip(x,y)]for x,y in zip(B0,B1)]).charpoly()
 assert sp.expand(f.subs(t,rr)-sum(int(co)*(C*l)**i for i,co in enumerate(pp.coeffs())))==0
 return str(sp.factor(f/C**n))

def main():
 T=load();A,P=grams(T)
 C=A[2];ct=[sum(x*x for x in c)for c in C]
 L=[tuple(range(32)),tuple(range(32,48))]
 O=[[[sum(c[i]*c[j]/ct[r]for r in z for c in [C[r]])for j in range(16)]for i in range(16)]for z in L]
 N=[[[P[0][i][j]*P[1][i][j]*ct[j]*int(j in z)for j in range(48)]for i in range(48)]for z in L]
 sing=calc(O[0],O[1],16)
 pair=calc(N[1],N[0],32)
 out=dict(singleton_pencil='rank1 cohort + t*rank2 cohort (divide by t afterwards)',singleton_factors=sing,
          pair_pencil='rank2 cohort + t*rank1 cohort',pair_factors=pair)
 Path('scout-D821-DPS48-signed-weight-symbolic-pencil.json').write_text(json.dumps(out,indent=2)+'\n')
 print(json.dumps(out))
if __name__=='__main__':main()
