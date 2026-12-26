#!/usr/bin/env python3
"""Exact finite algebra controls, not empirical certification of probability tails."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial
from random import Random
import json

rng=Random(202612261412)
counts={}
def check(name, expr, num=1):
    assert expr, name
    counts[name]=counts.get(name,0)+num

def H(i,j): return (-1)**((i&j).bit_count()&1)
def walsh(A):
    n=len(A); r=len(A[0])
    return [[sum(H(i,j)*A[j][a] for j in range(n)) for a in range(r)] for i in range(n)]
def zeros(r): return [[Q(0) for _ in range(r)] for _ in range(r)]
def ident(r): return [[Q(i==j) for j in range(r)] for i in range(r)]
def add(A,B): return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def sub(A,B): return [[x-y for x,y in zip(a,b)] for a,b in zip(A,B)]
def scale(A,b): return [[b*x for x in a] for a in A]
def outer(x): return [[u*v for v in x] for u in x]
def matmul(A,B): return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]
def trace(A): return sum(A[i][i] for i in range(len(A)))
def accumulate(mats,r):
    A=zeros(r)
    for M in mats: A=add(A,M)
    return A
def det(A):
    if not A: return Q(1)
    if len(A)==1: return A[0][0]
    return sum((-1)**j*A[0][j]*det([row[:j]+row[j+1:] for row in A[1:]]) for j in range(len(A)))
def psd(A):
    assert A==list(map(list,zip(*A)))
    return all(det([[A[i][j] for j in S] for i in S])>=0
        for k in range(1,len(A)+1) for S in combinations(range(len(A)),k))

# Exact arbitrary rational frames; no irrational normalization arithmetic.
for n in [2,4,8,16,32]:
  for r in range(1,min(n,4)+1):
    for case in range(5):
      U=[[Q(i==j) for j in range(r)] for i in range(n)]
      for _ in range(3*n):
        i,j=rng.sample(range(n),2)
        a,b=rng.choice([(Q(3,5),Q(4,5)),(Q(5,13),Q(-12,13)),(Q(7,25),Q(24,25))])
        x,y=U[i],U[j]
        U[i]=[a*u+b*v for u,v in zip(x,y)]
        U[j]=[-b*u+a*v for u,v in zip(x,y)]
      check("rational_frames",matmul(list(map(list,zip(*U))),U)==ident(r))
      X=U
      for stage in [1,2]:
        signs=[rng.choice([-1,1]) for _ in range(n)]
        X=walsh([[s*x for x in row] for s,row in zip(signs,X)])
        # unnormalized stage: X / n^(stage/2). A_i=n^(1-stage) X_i X_i^T.
        A=[scale(outer(row),Q(1,n**(stage-1))) for row in X]
        z=list(map(trace,A))
        M=scale(accumulate(A,r),Q(1,n))
        check("population_mean_entries",M==ident(r),r*r)
        for t in range(n):
          check("literal_rank_one_squares",matmul(A[t],A[t])==scale(A[t],z[t]),r*r)
        V=scale(accumulate([scale(a,x) for a,x in zip(A,z)],r),Q(1,n))
        for B in [Q(r,2),Q(r),Q(3*r,2),Q(3*r)]:
          cap=[a for a,x in zip(A,z) if x<=B]; drop=[a for a,x in zip(A,z) if x>B]
          b=sum(x for x in z if x>B)/n
          tail=sum(x*x for x in z if x>B)/n
          mu=scale(accumulate(cap,r),Q(1,n))
          check("truncated_psd_bias",psd(mu) and psd(sub(ident(r),mu)) and psd(sub(scale(ident(r),b),sub(ident(r),mu))),3)
          check("population_second_moment_guard",psd(sub(scale(ident(r),B+tail),V)))
          Vcap=scale(accumulate([scale(a,x) for a,x in zip(A,z) if x<=B],r),Q(1,n))
          check("truncated_square_psd_order",psd(sub(V,Vcap)))
        # Example literal nested samples in the monotonic coupling, exact normalization.
        perm=list(range(n)); rng.shuffle(perm)
        k=max(1,n//2); lo=max(0,k-1); hi=min(n,k+1)
        AA=[A[i] if z[i]<=2*r else zeros(r) for i in perm]
        Slo=accumulate(AA[:lo],r); Smid=accumulate(AA[:k],r); Shi=accumulate(AA[:hi],r)
        check("nested_psd_sampling",psd(sub(Smid,Slo)) and psd(sub(Shi,Smid)),2)
        if lo:
          check("lower_normalizer_identity",scale(scale(Slo,Q(1,lo)),Q(lo,k))==scale(Slo,Q(1,k)),r*r)
        check("upper_normalizer_identity",scale(scale(Shi,Q(1,hi)),Q(hi,k))==scale(Shi,Q(1,k)),r*r)

# Literal subgroup Walsh transform and two-round repeated buckets.
# Index i = h*m+b, product group H x K, v supported h*m. v raw has norm sqrt(s).
for s,m in [(2,2),(2,4),(2,8),(4,2),(4,4),(4,8),(8,2),(8,4),(8,8),(16,4)]:
  n=s*m
  v=[[int((i%m)==0)] for i in range(n)]
  u=walsh(v)
  check("first_subgroup_annihilator",all(u[i][0]==(s if i<m else 0) for i in range(n)),n)
  signs_cases=list(product([-1,1],repeat=m)) if m<=4 else [tuple(rng.choice([-1,1]) for _ in range(m)) for _ in range(25)]
  for eta in signs_cases:
    w=walsh([[eta[i]*u[i][0] if i<m else 0] for i in range(n)])
    expected=[s*sum(eta[a]*H(a,b) for a in range(m)) for b in range(m)]
    check("double_subgroup_repeated_coordinates",all(w[i][0]==expected[i%m] for i in range(n)),n)
    # x=w/(n*sqrt(s)); squared exactly.
    energy=[Q(a[0]**2,n*n*s) for a in w]
    check("literal_unit_energy",sum(energy)==1)
    bucket=[i*m for i in range(s)]
    E0=sum(energy[i] for i in bucket)
    check("dc_exact_energy",E0==Q(sum(eta)**2,m*m))
    # Enumerate literal subsets at small size; exact mean after avoidance.
    if n<=16:
      for k in range(1,min(4,n//2)+1):
        good=[J for J in combinations(range(n),k) if not any(i in bucket for i in J)]
        P=Q(len(good),comb(n,k)); Prod=Q(1)
        for i in range(k): Prod*=Q(n-i-s,n-i)
        check("hypergeometric_avoidance",P==Prod==Q(comb(n-s,k),comb(n,k)))
        mean=sum(Q(n,k)*sum(energy[i] for i in J) for J in good)/len(good)
        check("conditional_estimator_exact_mean",mean==Q(n,n-s)*(1-E0))
        if E0>=Q(1,4) and m>=16:
          check("markov_margin_algebra",mean<1)
    # On a coordinate subgroup frame, all bucket rank-one matrices are Walsh characters.
  r=s
  for signs in [tuple(1 for _ in range(s)),tuple(rng.choice([-1,1]) for _ in range(s))]:
    U=[[Q(i==j*m)*signs[j] for j in range(s)] for i in range(n)]
    X=walsh(U)
    # W orthogonal (unnormalized) character pattern. Row index h*m+b.
    W=[X[h*m] for h in range(s)]
    check("bucket_gram_orthogonality",matmul(W,list(map(list,zip(*W))))==scale(ident(s),s),s*s)
    for trial in range(8):
      k=rng.randrange(1,n+1); J=rng.sample(range(n),k)
      G=scale(accumulate([outer(X[i]) for i in J],s),Q(1,k))
      bucket_counts=[sum(i//m==h for i in J) for h in range(s)]
      diag=matmul(matmul(W,G),list(map(list,zip(*W))))
      desired=[[Q(s*s*bucket_counts[i],k) if i==j else Q(0) for j in range(s)] for i in range(s)]
      check("literal_multinomial_gram_diagonalization",diag==desired,s*s)

def compositions(k,b):
  if b==1:
    yield (k,)
  else:
    for j in range(k+1):
      for rest in compositions(k-j,b-1): yield (j,)+rest
for r in [2,3,4,5,8]:
  for k in range(1,11):
    for eps in [Q(1,8),Q(1,4),Q(1,2)]:
      target=(1-eps)*Q(k,r)
      a=b=c=total=Q(0)
      for C in compositions(k,r):
        mult=factorial(k)
        for z in C: mult//=factorial(z)
        P=Q(mult,r**k)
        total+=P
        lo0=C[0]<target; lo1=C[1]<target
        a+=P*lo0; b+=P*lo1; c+=P*(lo0 and lo1)
      check("multinomial_probability_mass",total==1)
      check("pairwise_undercount_nonpositive_covariance",c<=a*b)
# Exact type likelihood ratio at the mode, no numerical exponential.
for m in [2,3,4,8,16,32,55,128]:
  for j in range((m+1)//2,3*m//4+1):
    q=Q(j,m)
    masses=[comb(m,i)*q**i*(1-q)**(m-i) for i in range(m+1)]
    check("binomial_type_mode",masses[j]>=max(masses) and sum(masses)==1)
    check("binomial_type_lower_prefactor",masses[j]>=Q(1,m+1))
    ratio=Q(1,2)**m/(q**j*(1-q)**(m-j))
    check("exact_likelihood_ratio_at_type",masses[j]*ratio==Q(comb(m,j),2**m))
# Budget controls use ceil base-2 log, an elementary upper on natural log.
for L in [1,2,8,16,64,256,2**20,2**100]:
  for d in [6,12,24,64,128,256]:
    ep=Q(1,2**d)
    K=L/ep**2+L*L/ep
    check("literal_budget_identity",K*ep==L*(1/ep+L))
    logK=(int(2*K)+1).bit_length()
    check("uniform_budget_log_comparison",L*(L+logK)<=4*(L+1/ep)**2)
    for z in [1,2,7,2**10]:
      N=K*z
      logN=(int(2*N)+1).bit_length()
      check("uniform_width_variance_comparison",L**3*(L+logN)/(N*ep**2)<=4*K)
print(json.dumps({"schema":"exact-walsh-high-confidence-controls-v1","counts":dict(sorted(counts.items())),"total":sum(counts.values()),"scope":"Exact finite rational identities; analytical probability inequalities and asymptotic claims are not empirical tests."},sort_keys=True,indent=2))
