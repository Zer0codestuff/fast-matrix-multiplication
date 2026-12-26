#!/usr/bin/env python3
from fractions import Fraction as F
import random,json
from collections import Counter
from itertools import product
R=random.Random(1349); C=Counter()
def check(k,b): assert b,k; C[k]+=1
def dot(x,y): return sum((a*b for a,b in zip(x,y)),F(0))
for m,n in product(range(1,7),range(1,9)):
    cols=[[F(R.randint(-5,5),R.randint(1,7)) for _ in range(m)] for j in range(n)]
    e2=e4=F(0); N=2**n
    for s in product((-1,1),repeat=n):
        z=[sum((si*x[i] for si,x in zip(s,cols)),F(0)) for i in range(m)]
        v=dot(z,z); e2+=v/N; e4+=v*v/N; C['literal_sign_sums']+=1
    norm=sum((dot(x,x) for x in cols),F(0))
    check('rademacher_second',e2==norm)
    check('rademacher_fourth',e4<=3*norm*norm)
for n in range(2,10):
    for j in range(15):
        Z=[[F(R.randint(-3,3),R.randint(1,4)) for i in range(n)] for k in range(n)]
        S=[[dot(x,y) for y in Z] for x in Z]
        q,y=R.sample(range(n),2)
        xp=[F(i==q)+F(i==y) for i in range(n)]
        xm=[F(i==q)-F(i==y) for i in range(n)]
        v=lambda x:sum((x[i]*S[i][l]*x[l] for i,l in product(range(n),repeat=2)),F(0))
        check('exact_polarization',(v(xp)-v(xm))/4==S[q][y])
for r in (1,2,3,7,16,128,1024,32768):
    cases=[(z*z/r,z) for z in (F(1,8),F(1,4),F(1,2),F(1))]
    cases +=[(max(F(1,r),t),F(1)) for t in (F(1,16),F(1,4),F(1))]
    for t,z in cases:
        for eps in (F(1,2),F(1,8),F(1,128),t*t/F(16)):
            alpha=1-eps; a=alpha*z; d=2*t*(alpha+a)**2/a
            rate=min(1/t,F(r,z)) if z<1 else 1/t
            P=min(F(1,4),eps*rate/32)
            D1=(eps-P*a/r)/(1-P); D2=(eps-P*d)/(1-P)
            check('correct_z_regime',z*z==r*t if z<1 else r*t>=1)
            check('nonnegative_complement',D1>=0 and D2>=0)
            check('exact_top_isotropy',alpha+P*a/r+(1-P)*D1==1)
            check('exact_tail_isotropy',alpha+P*d+(1-P)*D2==1)
            check('bad_normal_solution_squared',a*d/(alpha+a)**2==2*t)
            check('actual_strict_failure',1+a*d/(alpha+a)**2>1+t)
            check('probability_order',P>=min(F(1),eps*rate)/32)
            check('top_cost',P*a/r<=eps/2)
            check('tail_cost',P*d<=eps/2)
print(json.dumps({'status':'PASS','checks':dict(sorted(C.items())),'total_literal_checks':sum(C.values())},sort_keys=True,indent=2))
