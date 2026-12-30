#!/usr/bin/env python3
"""Exact finite checks for the fixed-family agnostic meta risk theorem."""
from itertools import product, permutations
from collections import Counter, defaultdict
from math import comb
from fractions import Fraction as Q
import json

C=Counter()
def check(tag,x):
    assert x,tag
    C[tag]+=1
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def compositions(n,d):
    if d==1: yield (n,);return
    for j in range(n+1):
        for v in compositions(n-j,d-1): yield (j,)+v

# Three actual finite families, on the same three labeled symbols.
f=(0,1,1); g=(1,0,1); h=(1,1,0); one=(1,1,1)
def risk(F,p):return min(dot(a,p) for a in F)
for D in range(1,21):
    for counts in compositions(D,3):
        p=tuple(Q(x,D) for x in counts)
        af,ag,ah=(risk([a],p) for a in (f,g,h))
        ac=risk([f,g],p)
        check('affine_pair',af-ag==p[1]-p[0])
        check('physical_nonaffine_gap',ac-ah==p[2]-max(p[0],p[1]))
        check('dominant_class',min(ac,af,ag,risk([one],p))==ac)
        check('pointwise_redundant',risk([one],p)>=Q(1,2)*(af+ag))
# Actual essential unique optima and affine-piece kink along the selected interior line.
for k in range(-40,41):
    x=Q(k,160)
    p=(Q(3,8)+x,Q(3,8)-x,Q(1,4))
    check('actual_kink',risk([f,g],p)-risk([h],p)==-Q(1,8)-abs(x))
check('both_essential',risk([f,g],(1,0,0))<risk([h],(1,0,0)) and risk([f,g],(0,0,1))>risk([h],(0,0,1)))

# Explicit rational matched measures, using even finite differences (finite
# controls, NOT the asymptotically stronger Fejer bound of the proof).
def priors(k,w):
    m=k+1 if (k+1)%2==0 else k+2
    pts=[w*Q(2*j-m,m) for j in range(m+1)]
    a=[(x,Q(comb(m,j),2**(m-1))) for j,x in enumerate(pts) if j%2==0]
    b=[(x,Q(comb(m,j),2**(m-1))) for j,x in enumerate(pts) if j%2==1]
    return a,b
def integ(P,f):return sum(w*f(x) for x,w in P)
def law(theta):return (Q(3,8)+theta,Q(3,8)-theta,Q(1,4))
def gap(theta):return risk([f,g],law(theta))-risk([h],law(theta))
eta=Q(1,8)
for k in range(1,33):
    for w in [Q(1,8),Q(1,32),Q(1,128)]:
        a,b=priors(k,w)
        check('prior_probability',integ(a,lambda x:1)==integ(b,lambda x:1)==1)
        for j in range(k+1):
            check('exact_matched_moment',integ(a,lambda x:x**j)==integ(b,lambda x:x**j))
        ga=integ(a,gap);gb=integ(b,gap)
        check('exact_kink_moment_gap',ga!=gb)
        # Reference Q consists of point masses where gap is -1 or +1.
        u=(1-eta*(ga+gb)/(2*(1-eta)))/2
        check('real_facet_mixture_weights',0<u<1)
        da=(1-eta)*(2*u-1)+eta*ga
        db=(1-eta)*(2*u-1)+eta*gb
        check('actual_opposite_meta_winners',da==-db==eta*(ga-gb)/2 and da!=0)

# Check physical multinomial observation likelihoods/actual L2 expansion.
P0=law(Q(0)); lam=Q(1,P0[0])+Q(1,P0[1])
for k in range(1,6):
    for n in range(1,8):
        for w in [Q(1,16),Q(1,64)]:
            a,b=priors(k,w)
            for x in [-w,Q(0),w]:
                for y in [-w,Q(0),w]:
                    literal=sum(law(x)[i]*law(y)[i]/P0[i] for i in range(3))**n
                    check('physical_likelihood_inner_product',literal==(1+lam*x*y)**n)
            l2=Q(0);tv=Q(0);mass=[Q(0),Q(0)]
            for cnt in compositions(n,3):
                # Each physical ordered atom with these counts has the same density.
                mult=comb(n,cnt[0])*comb(n-cnt[0],cnt[1])
                def atom(theta):
                    p=law(theta)
                    return p[0]**cnt[0]*p[1]**cnt[1]*p[2]**cnt[2]
                pa=integ(a,atom);pb=integ(b,atom);base=atom(Q(0))
                mass[0]+=mult*pa;mass[1]+=mult*pb
                l2+=mult*(pa-pb)**2/base;tv+=mult*abs(pa-pb)/2
                if n<=k:check('exact_physical_task_indistinguishability',pa==pb)
            expr=sum(Q(comb(n,j))*lam**j*(integ(a,lambda x:x**j)-integ(b,lambda x:x**j))**2 for j in range(k+1,n+1))
            check('literal_full_task_L2',l2==expr)
            check('physical_probability_normalized',mass==[1,1])
            check('exact_TV_bound',4*tv**2<=l2)

# Fejer signed-density spectral support and rational pi-scaled cusp integral.
for k in range(1,301):
    L=k+1
    F={j:1-Q(abs(j),L) for j in range(-L+1,L)}
    S=defaultdict(Q)
    for j,c in F.items():
        S[j+4*L]+=c/2; S[j-4*L]+=c/2
    check('Fejer_normalization_and_positive_spectrum',F[0]==1 and all(c>=0 for c in F.values()))
    check('modulated_moments_annihilate',all(S[j]==0 for j in range(-k,k+1)))
    # pi times Fourier coefficient of |sin theta| at nonzero even index j:
    # -2/(j^2-1). This dot product with S is exact rational.
    signed=sum(c*(-Q(2,j*j-1)) for j,c in S.items() if j and j%2==0)
    check('Fejer_cusp_omega_inverse_degree',signed<0 and -signed>=Q(1,100*L))
    check('Fejer_symmetric_spectrum',all(S[j]==S[-j] for j in S))

# Actual independent-block empirical moments, conditional on one fixed center.
for P in [(Q(1,3),Q(1,3),Q(1,3)),(Q(1,2),Q(1,3),Q(1,6))]:
    for center in [(Q(1,4),Q(1,4),Q(1,2)),(Q(1,3),Q(1,3),Q(1,3))]:
        for r in [Q(1,2),Q(1,4),Q(1)]:
            mean=[(p-q)/r for p,q in zip(P,center)]
            for B in range(1,5):
                m1=[];m2=[]
                for j in range(3):
                    a=b=Q(0)
                    for tape in product(range(3),repeat=B):
                        wt=Q(1)
                        for x in tape:wt*=P[x]
                        z=(Q(tape.count(j),B)-center[j])/r
                        a+=wt*z;b+=wt*z*z
                    m1.append(a);m2.append(b)
                    check('actual_block_first_moment',a==mean[j])
                    check('actual_block_second_moment',b==mean[j]**2+P[j]*(1-P[j])/(B*r*r))
                for s in range(1,6):
                    for mon in product(range(3),repeat=s):
                        a=b=Q(1);true=Q(1)
                        for j in mon:a*=m1[j];b*=m2[j];true*=mean[j]
                        check('independent_monomial_exact',a==true)
                        check('independent_monomial_variance',b>=a*a)

# Chebyshev recurrence exact integer coefficients and coefficient norm.
T0=[1];T1=[0,1]
for n in range(0,81):
    T=T0 if n==0 else T1
    check('Chebyshev_coefficient_bound',sum(abs(x) for x in T)<=3**n)
    for x in [Q(-1),Q(-2,3),Q(0),Q(1,4),Q(1)]:
        value=sum(a*x**i for i,a in enumerate(T))
        check('Chebyshev_polynomial_bounded',abs(value)<=1)
    if n>=1:
        nxt=[0]+[2*a for a in T1]
        for j,a in enumerate(T0):nxt[j]-=a
        T0,T1=T1,nxt

print(json.dumps({'counts':dict(sorted(C.items())),'total':sum(C.values()),'status':'PASS'},sort_keys=True,indent=2))
