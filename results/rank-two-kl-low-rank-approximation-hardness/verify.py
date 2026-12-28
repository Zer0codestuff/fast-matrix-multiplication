#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
from math import comb,isqrt
import json
C=Counter()
def eq(a,b,k):
    assert a==b,(k,a,b);C[k]+=1
def le(a,b,k):
    assert a<=b,(k,a,b);C[k]+=1
def lt(a,b,k):
    assert a<b,(k,a,b);C[k]+=1
def dot(x,y): return sum((a*b for a,b in zip(x,y)),F(0))
def log_interval_near(x,terms=8):
    assert x>0
    z=(x-1)/(x+1);v=2*sum((z**(2*i+1)/F(2*i+1) for i in range(terms)),F(0))
    err=2*abs(z)**(2*terms+1)/(F(2*terms+1)*(1-z*z))
    return v-err,v+err
def rot(x,y,t):
    c=(1-t*t)/(1+t*t);s=2*t/(1+t*t)
    eq(c*c+s*s,F(1),'literal_rational_rotation')
    return [c*a+s*b for a,b in zip(x,y)]
# Actual nonsymmetric rank-two positive doubly stochastic matrices near balanced faces.
for n in (4,16):
  rt=isqrt(n);eps_target=F(1,10**4*n**10)
  for pattern in range(4):
    perm=[(i*(1+2*pattern)+pattern)%n for i in range(n)]
    u0=[F(1 if ((j//2)%2)==0 else -1,rt) for j in perm]
    h1=[F(1 if j%2==0 else -1,rt) for j in perm]
    h2=[a*b*rt for a,b in zip(u0,h1)]
    for a,b in combinations((u0,h1,h2),2):eq(dot(a,b),0,'orthogonal_physical_directions')
    for z in (u0,h1,h2):eq(sum(z),0,'zero_sum_directions');eq(dot(z,z),1,'unit_directions')
    for j,k in product((-3,-1,1,2),(-2,1,4)):
      t=F(j,10**6*n**14);s=F(k,10**6*n**14)
      u=rot(u0,h1,t);v=rot(u0,h2,s)
      M,m=max(u),-min(u);P,q=max(v),-min(v)
      sig=min(F(1),1/(n*M*q),1/(n*m*P))*(1-F(1,10**6*n**14))
      X=[[F(1,n)+sig*a*b for b in v] for a in u]
      for row in X:eq(sum(row),1,'actual_DS_rows')
      for col in zip(*X):eq(sum(col),1,'actual_DS_cols')
      for row in X:
        for x in row:lt(0,x,'actual_positive_X')
      eq(sum(X[i][i] for i in range(n)),1+sig*dot(u,v),'actual_trace_identity')
      # Full literal rank-two representation and selected ordinary 3x3 minors.
      for i,j0 in product(range(n),repeat=2):eq(X[i][j0]-F(1,n),sig*u[i]*v[j0],'rank_one_residual_cells')
      for ids in combinations(range(n),3):
        rows=list(ids);cols=[(r+pattern)%n for r in rows]
        a,b,c0=[[X[i][l] for l in cols] for i in rows]
        eq(a[0]*(b[1]*c0[2]-b[2]*c0[1])-a[1]*(b[0]*c0[2]-b[2]*c0[0])+a[2]*(b[0]*c0[1]-b[1]*c0[0]),0,'actual_rank_two_minors')
      elo=ehi=F(0)
      for i in range(n):
        lo,hi=log_interval_near(F(n,2)*X[i][i]);elo-=hi;ehi-=lo
      le(ehi,eps_target,'actual_near_log_optimum')
      et=1-sig*dot(u,v)
      le(F(n,2)*et+sum((X[i][i]-F(2,n))**2 for i in range(n))/2,elo,'actual_strong_convex_diag_loss')
      le(et,F(2,n)*ehi,'actual_trace_deficit_log')
      eq(sum((M-x)*(x+m) for x in u),n*M*m-1,'actual_endpoint_slack_u')
      eq(sum((P-x)*(x+q) for x in v),n*P*q-1,'actual_endpoint_slack_v')
      for left,right,z in ((M,m,u),(P,q,v)):
        le(0,n*left*right-1,'endpoint_product_lower');le(n*left*right-1,4*et,'endpoint_product_upper')
        le(sum(min(left-x,x+right) for x in z),4*et*rt,'linear_rounding_distance')
      le(sig*M*q,F(1,n),'cross_cap_endpoint_1');le(sig*m*P,F(1,n),'cross_cap_endpoint_2')
      le(sig*sig/F(n),sig*M*q,'cross_endpoint_lower_1');le(sig*sig/F(n),sig*m*P,'cross_endpoint_lower_2')
      S=[i for i in range(n) if u[i]>0];T=[i for i in range(n) if u[i]<0]
      eq(S,[i for i in range(n) if v[i]>0],'actual_aligned_signs');eq(len(S),n//2,'actual_balance')
      for i,j0 in list(product(S,T))+list(product(T,S)):
        le(X[i][j0],10*et*rt,'actual_linear_cross_trace_loss')
        le(X[i][j0],20*n*elo,'actual_linear_cross_likelihood_loss')
# Graph perturbation and exact likelihood coefficient (no logarithmic rounding needed).
for n in (4,6):
  E=list(combinations(range(n),2)); masks=range(1<<len(E)) if n==4 else [0,1,3,7,31,127,255,12345,23456,(1<<len(E))-1]
  for mask in masks:
    ed={e for j,e in enumerate(E) if mask>>j&1};de=F(1,4096);A=[[F(0) for _ in range(n)] for _ in range(n)]
    for i,j in E:A[i][j]=A[j][i]=de*int((i,j) in ed)+de*de
    for i in range(n):A[i][i]=1-sum(A[i])
    for i in range(n):
      eq(sum(A[i]),1,'graph_actual_row_sum');lt(sum(A[i][j] for j in range(n) if j!=i),A[i][i],'graph_actual_diag_dom')
      for j in range(n):
        lt(0,A[i][j],'graph_actual_positive');eq(A[i][j],A[j][i],'graph_actual_symmetric')
        eq((A[i][j]/(de*de)).denominator,1,'graph_scaled_integer_cell')
    for U in combinations(range(n),n//2):
      if 0 not in U:continue
      U=set(U);cut=sum((i in U)!=(j in U) for i,j in ed)
      X=[[F(2,n)-de/F(n) if (i in U)==(j in U) else de/F(n) for j in range(n)] for i in range(n)]
      for row in X:eq(sum(row),1,'balanced_candidate_actual_DS')
      cross=sum(A[i][j] for i,j in product(range(n),repeat=2) if (i in U)!=(j in U))
      eq(cross,2*(de*cut+de*de*n*n/4),'literal_cross_coefficient')
      a=(2-de)/n;b=de/n
      parts={a:F(0),b:F(0)}
      for i,j in product(range(n),repeat=2):parts[X[i][j]]+=A[i][j]
      eq(parts[a],n-cross,'literal_within_log_coefficient');eq(parts[b],cross,'literal_between_log_coefficient')
      lt(0,a-b*b/a,'symmetric_nonnegative_gram_sqrt_guard')
      for ids in combinations(range(n),3):
        aa,bb,cc=[[X[i][j] for j in ids] for i in ids]
        eq(aa[0]*(bb[1]*cc[2]-bb[2]*cc[1])-aa[1]*(bb[0]*cc[2]-bb[2]*cc[0])+aa[2]*(bb[0]*cc[1]-bb[1]*cc[0]),0,'actual_balanced_candidate_rank')
# Complexity reduction: extend arbitrary cut by isolates, complement all balanced bipartitions.
for n0 in (3,4):
  e0=list(combinations(range(n0),2));Eall=list(combinations(range(2*n0),2))
  for mask in range(1<<len(e0)):
    ed={e for j,e in enumerate(e0) if mask>>j&1};comp=set(Eall)-ed
    mx=max(sum((i in U)!=(j in U) for i,j in ed) for bits in product((0,1),repeat=n0) for U in [{i for i,b in enumerate(bits) if b}])
    vals=[]
    for U0 in combinations(range(2*n0),n0):
      U=set(U0);a=sum((i in U)!=(j in U) for i,j in ed);b=sum((i in U)!=(j in U) for i,j in comp)
      eq(a+b,n0*n0,'actual_complement_bisection');vals.append(b)
    eq(min(vals),n0*n0-mx,'exact_maxcut_to_min_bisection')
# Symbolic rational guards replacing astronomical denominators by proved binomial upper bound.
for n in range(4,202,2):
    H=1000*n**4;delta_bound=F(384,H**4);Smin=F(H,2);Smax=F(H)
    le(F(1,comb(H,4)),delta_bound,'binomial_delta_guard')
    le(20*delta_bound*n*n*Smax,F(1,10**4*n**10),'explicit_epsilon_threshold')
    lt(4*n*delta_bound,1,'SPD_laplacian_guard')
    le(delta_bound*(Smax+1),1,'upper_interval_tail_guard')
    le(n*n*(20+7*n)+2*n**3,Smin/4,'lower_logarithm_gap_guard')
    le(3*n*n,Smin/4,'upper_logarithm_gap_guard')
    lt(20+7*n,Smin,'positive_cross_log_coefficient')
    # Symbolic proof of integer balance margin: square both sides of sqrt bound after rational slack.
    emax=F(2,n)*F(1,10**4*n**10)
    rem=F(1,n)-18*n*n*emax;lt(0,rem,'balance_rational_slack')
    lt(2*F(1,10**4*n**10)*n*n,rem*rem,'balance_sqrt_guard')
    lt(2*emax,F(1,n*n),'aligned_sign_sqrt_guard')
    lt((4*emax)**2*n,F(1,16*n*n),'endpoint_sign_sqrt_guard')
# log2 and log(400000) guards: alternating-free positive series/atanh rational bounds.
lo,hi=log_interval_near(F(2),12);lt(F(1,2),lo,'log2_lower');lt(hi,1,'log2_upper')
lt(400000,sum(F(20)**j/F(__import__('math').factorial(j)) for j in range(20)),'exp20_log_guard')
print(json.dumps({'status':'PASS','checks':dict(sorted(C.items())),'total':sum(C.values())},sort_keys=True,indent=2))
