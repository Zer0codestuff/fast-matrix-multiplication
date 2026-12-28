#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import combinations,product
from collections import Counter
from math import factorial,isqrt
import json
C=Counter()
def eq(a,b,k): assert a==b,(k,a,b);C[k]+=1
def le(a,b,k): assert a<=b,(k,a,b);C[k]+=1
def lt(a,b,k): assert a<b,(k,a,b);C[k]+=1
# Rational analytic guards for S0=100 log n, using 1<=log n<=n.
for n in range(4,202,2):
    de=F(1,n**100);Slo=F(100);Shi=F(100*n);e0=20*de*n*n*Shi
    le(e0,F(1,10**4*n**10),'polynomial_delta_rigidity_guard')
    le(32*n**3*e0,1,'within_log_debit_guard')
    le(de*n*n*Shi,F(1,2),'background_debit_guard')
    le(F(1,n)+F(103,200)*de*n*n*Shi,1,'upper_base_and_background_guard')
    le(F(16,100),F(1,4),'cross_log_relative_margin')
    for k in (1,n//2,n*n):
      gt=4*de*Slo*k
      yes=F(11,5)*de*Slo*k+de;no=F(3,2)*de*Slo*4*k-de
      le(de*Slo*k,gt-yes,'yes_threshold_margin');le(de*Slo*k,no-gt,'no_threshold_margin')
      lt(2,de*Slo*k/de**2,'integer_scaled_gap')
    lt(4*n*de,1,'integer_SPD_guard')
# Actual polynomial-scale integer matrices and the alternative tau=n^-2 delta candidates.
for n in (4,6,8):
    E=list(combinations(range(n),2));M=len(E)
    for mask in (0,1,7,31,(1<<M)-1,((1<<M)-1)//3):
      ed={e for j,e in enumerate(E) if mask>>j&1};de=F(1,n**100);scale=1/de**2;tau=de/n**2
      A=[[F(0) for _ in range(n)] for _ in range(n)]
      for i,j in E:A[i][j]=A[j][i]=de*int((i,j) in ed)+de*de
      for i in range(n):A[i][i]=1-sum(A[i])
      B=[[scale*x for x in row] for row in A]
      for i,row in enumerate(B):
        eq(sum(row),n**200,'actual_integer_marginals')
        lt(sum(x for j,x in enumerate(row) if i!=j),row[i],'actual_integer_diag_dom')
        for x in row:
          eq(x.denominator,1,'actual_polynomial_integer_entry');lt(0,x,'actual_positive_integer');le(x,n**200,'actual_polynomial_entry_cap')
      for U in combinations(range(n),n//2):
        if 0 not in U: continue
        U=set(U);cut=sum((i in U)!=(j in U) for i,j in ed)
        X=[[F(2,n)-tau/n if (i in U)==(j in U) else tau/n for j in range(n)] for i in range(n)]
        for row in X:eq(sum(row),1,'projector_with_new_tau_actual_DS')
        cross=sum(A[i][j] for i,j in product(range(n),repeat=2) if (i in U)!=(j in U))
        eq(cross,2*(de*cut+de*de*n*n/4),'polynomial_delta_cross_mass')
        a=(2-tau)/n;b=tau/n
        within=sum(A[i][j] for i,j in product(range(n),repeat=2) if X[i][j]==a)
        eq(within,n-cross,'actual_new_tau_likelihood')
        lt(0,a-b*b/a,'symmetric_factor_actual_positive_guard')
# Check the claimed elementary log(40000)<11 via e^11 lower series.
lt(40000,sum(F(11)**j/F(factorial(j)) for j in range(30)),'log40000_guard')
print(json.dumps({'status':'PASS','checks':dict(sorted(C.items())),'total':sum(C.values())},sort_keys=True,indent=2))
