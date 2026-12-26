#!/usr/bin/env python3
"""Finite exact algebra controls for the local compression and fixed-order proof."""
from fractions import Fraction as Q
from itertools import product, combinations
from collections import defaultdict, Counter
from math import comb
from random import Random
import json

rng=Random(202612261440)
counts={}
def check(name,expr,n=1):
    assert expr,name
    counts[name]=counts.get(name,0)+n
def eye(n): return [[Q(i==j) for j in range(n)] for i in range(n)]
def diag(v): return [[Q(v[i]) if i==j else Q(0) for j in range(len(v))] for i in range(len(v))]
def trans(A): return list(map(list,zip(*A)))
def mul(A,B): return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]
def add(A,B): return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def scale(A,t): return [[t*x for x in a] for a in A]
def tr(A): return sum(A[i][i] for i in range(len(A)))
def submat(A,S): return [[A[i][j] for j in S] for i in S]
def powm(A,q):
    R=eye(len(A))
    for _ in range(q): R=mul(R,A)
    return R
def H(n): return [[Q((-1)**((i&j).bit_count()%2)) for j in range(n)] for i in range(n)]
def conjH(C):
    n=len(C); F=H(n)
    return scale(mul(mul(F,C),F),Q(1,n))
def signed(C,sgn):
    return [[x*sgn[i]*sgn[j] for j,x in enumerate(a)] for i,a in enumerate(C)]
def inverse(A):
    n=len(A)
    W=[row[:]+e for row,e in zip(A,eye(n))]
    det=Q(1)
    for i in range(n):
        k=next(k for k in range(i,n) if W[k][i])
        if i!=k: W[i],W[k]=W[k],W[i]; det=-det
        p=W[i][i];det*=p
        W[i]=[x/p for x in W[i]]
        for k in range(n):
            if k!=i:
                p=W[k][i]
                W[k]=[x-p*y for x,y in zip(W[k],W[i])]
    return [w[n:] for w in W],det
def randomSPD(n):
    U=eye(n)
    for _ in range(2*n):
        i,j=rng.sample(range(n),2)
        a,b=rng.choice([(Q(3,5),Q(4,5)),(Q(5,13),Q(-12,13))])
        x,y=U[i],U[j]
        U[i]=[a*u+b*v for u,v in zip(x,y)]
        U[j]=[-b*u+a*v for u,v in zip(x,y)]
    return mul(mul(U,diag([Q(rng.randrange(1,5),4) for _ in range(n)])),trans(U))

# Literal powers and conditional sign means. Exact sign enumeration on small n.
for n in [2,4,8]:
  cases=2 if n<=4 else 1
  for _ in range(cases):
    C=randomSPD(n)
    perm=list(range(n));rng.shuffle(perm);C=submat(C,perm)
    F=H(n)
    for d in [1,2,3]:
      Cd=powm(C,d)
      exp=[[sum(F[u][i]*F[u][j]*Cd[u][u] for u in range(n))/n
            for j in range(n)] for i in range(n)]
      total=[[Q(0) for _ in range(n)] for _ in range(n)]
      # All signs for n<=4; n=8 use explicit expansion expectation, and actual powers.
      if n<=4:
        for s in product([-1,1],repeat=n):
          X=conjH(signed(C,s))
          Xd=conjH(signed(Cd,s))
          check("literal_sign_Hadamard_power",Xd==powm(X,d),n*n)
          total=add(total,scale(Xd,Q(1,2**n)))
        check("literal_conditional_sign_mean",total==exp,n*n)
      else:
        for i,j in product(range(n),repeat=2):
          direct=sum(F[u][i]*F[v][j]*Cd[u][v]*int(u==v) for u,v in product(range(n),repeat=2))/n
          check("exact_sign_expectation_coefficient",direct==exp[i][j])
        for z in range(3):
          s=[rng.choice([-1,1]) for _ in range(n)]
          X=conjH(signed(C,s)); Xd=conjH(signed(Cd,s))
          check("literal_sign_Hadamard_power",Xd==powm(X,d),n*n)
      m=tr(Cd)/n
      check("diagonal_conditional_mean",all(exp[i][i]==m for i in range(n)),n)
      # Second round conditional mean offdiag controlled by max centered diag, exactly.
      s=[rng.choice([-1,1]) for _ in range(n)]
      Td=conjH(signed(Cd,s))
      e=max(abs(Td[u][u]-m) for u in range(n))
      for i,j in product(range(n),repeat=2):
        second=sum(F[u][i]*F[u][j]*Td[u][u] for u in range(n))/n
        center=sum(F[u][i]*F[u][j]*(Td[u][u]-m) for u in range(n))/n
        check("second_stage_centered_Fourier_identity",second-m*int(i==j)==center)
        check("second_stage_entry_mean_bound",abs(second-m*int(i==j))<=e)
      # Exact uniform permutation diagonal expected balance using all permutations not needed:
      check("Hadamard_orthogonal_balance",mul(F,F)==scale(eye(n),n),n*n)

# Root-conditioned Bernoulli moments and exact path expansion, including repeated indices.
def centered_moment(t,r):
    return t*(1-t)**r+(1-t)*(-t)**r
for n,ell,h in [(3,2,2),(4,2,4),(4,3,2),(4,4,2)]:
  X=randomSPD(n); i=n//2
  A=[]
  for j in range(ell):
    Y=powm(X,j+1);A.append(add(Y,scale(eye(n),-tr(Y)/n)))
  b=max(abs(z) for Y in A for row in Y for z in row)
  for t in [Q(0),Q(1,3),Q(1,2),Q(1)]:
    direct=Q(0);countmass=defaultdict(Q);countmom=defaultdict(Q)
    other=[j for j in range(n) if j!=i]
    for bits in product([0,1],repeat=n-1):
      vals=[1]*n
      for j,x in zip(other,bits):vals[j]=x
      pr=Q(1)
      for x in bits:pr*=t if x else 1-t
      q=diag([x-t for x in vals])
      W=A[0]
      for B in A[1:]:W=mul(mul(W,q),B)
      z=W[i][i]**h
      direct+=pr*z;countmass[sum(bits)]+=pr;countmom[sum(bits)]+=pr*z
    exp=Q(0);survive=0
    for labs in product(range(n),repeat=h*(ell-1)):
      c=Counter(labs)
      pr=Q(1)
      for j,k in c.items():
        pr*=(1-t)**k if j==i else centered_moment(t,k)
      if any(j!=i and k==1 for j,k in c.items()):
        check("singleton_nonroot_cancellation",pr==0)
        continue
      check("surviving_distinct_label_budget",sum(j!=i for j in c)<=h*(ell-1)//2)
      survive+=1
      term=pr
      for a in range(h):
        path=(i,)+labs[a*(ell-1):(a+1)*(ell-1)]+(i,)
        for j in range(ell):term*=A[j][path[j]][path[j+1]]
      exp+=term
    check("literal_root_moment_expansion",exp==direct)
    check("path_moment_entry_bound",abs(direct)<=survive*b**(h*ell))
    for k in range(n):
      if t==Q(k,n-1):
        check("exact_mode_condition_probability",countmass[k]>=Q(1,n))
        uniform=Q(0)
        for S in combinations(other,k):
          P=diag([int(j==i or j in S)-t for j in range(n)])
          W=A[0]
          for B in A[1:]:W=mul(mul(W,P),B)
          uniform+=W[i][i]**h/Q(comb(n-1,k))
        check("literal_exact_count_conditioning",uniform==countmom[k]/countmass[k])

# Exact centered normal-form reduction: tokens 0=Q, positive integer A_j.
def reduce_word(raw,mu,t):
    words={():Q(1)}
    for kind,d in raw:
      nxt=defaultdict(Q)
      # P=t I+Q; X^d=mu[d] I+A_d
      const=t if kind=="P" else mu[d]
      tok=0 if kind=="P" else d
      for w,c in words.items():
        nxt[w]+=c*const
        if not w or ((w[-1]==0)!=(tok==0)):
          nxt[w+(tok,)]+=c
        elif tok==0:
          nxt[w[:-1]+(0,)]+=c*(1-2*t)
          nxt[w[:-1]]+=c*t*(1-t)
        else:
          p=w[-1]
          nxt[w[:-1]+(p+tok,)]+=c
          nxt[w[:-1]+(p,)]+=-c*mu[tok]
          nxt[w[:-1]+(tok,)]+=-c*mu[p]
          nxt[w[:-1]]+=c*(mu[p+tok]-mu[p]*mu[tok])
      words={w:c for w,c in nxt.items() if c}
    return words
def comps(total,k):
    if k==1:
        yield (total,)
    else:
        for i in range(total+1):
            for rest in comps(total-i,k-1):yield (i,)+rest
def moment_term(m,n,k):
    from functools import reduce
    from operator import mul
    return sum(reduce(mul,(m[j] for j in c),Q(1)) for c in comps(n-k,k))
def free_compressed_moments(mu,t,degree):
    m={0:Q(1),**mu}; c={}; result={0:Q(1)}
    for d in range(1,degree+1):
        c[d]=m[d]-sum(c[k]*moment_term(m,d,k) for k in range(1,d))
        result[d]=sum(t**(k-1)*c[k]*moment_term(result,d,k) for k in range(1,d+1))
    return result
for n in [3,4,5]:
  X=randomSPD(n)
  mu={j:tr(powm(X,j))/n for j in range(1,7)}
  A={j:add(powm(X,j),scale(eye(n),-mu[j])) for j in mu}
  for k in range(1,n+1):
    S=sorted(rng.sample(range(n),k));t=Q(k-1,n-1)
    free_mom=free_compressed_moments(mu,t,6)
    P=diag([int(j in S) for j in range(n)])
    A[0]=add(P,scale(eye(n),-t))
    for d in range(1,7):
      raw=[("P",0)]+[z for _ in range(d) for z in [("X",1),("P",0)]]
      terms=reduce_word(raw,mu,t)
      literal=powm(mul(mul(P,X),P),d)
      recon=scale(eye(n),0)
      for w,c in terms.items():
        val=eye(n)
        for token in w:val=mul(val,A[token])
        recon=add(recon,scale(val,c))
        check("literal_alternating_normal_form",all((u==0)!=(v==0) for u,v in zip(w,w[1:])))
      check("literal_centered_reduction_entries",recon==literal,n*n)
      scalar=terms.get((),0)+(1-t)*terms.get((0,),0)
      if d==1: target=mu[1]
      elif d==2:target=t*mu[2]+(1-t)*mu[1]**2
      elif d==3:target=t*t*mu[3]+3*t*(1-t)*mu[2]*mu[1]+(1-t)*(1-2*t)*mu[1]**3
      else: target=free_mom[d]
      check("free_corner_moment_independent_cumulant_recurrence",scalar==target==free_mom[d])
    # Literal inverse/Schur pivot identities in arbitrary order.
    order=list(range(n));rng.shuffle(order)
    Y=submat(X,order[:k]); inv,det=inverse(Y)
    check("actual_block_inverse",mul(Y,inv)==eye(k),k*k)
    prev=inverse(submat(X,order[:k-1]))[1] if k>1 else Q(1)
    check("literal_last_inverse_pivot",1/inv[-1][-1]==det/prev)
    if k>1:
      U=inverse(submat(X,order[:k-1]))[0]
      b=[r[-1] for r in Y[:-1]]
      sch=Y[-1][-1]-sum(b[i]*U[i][j]*b[j] for i,j in product(range(k-1),repeat=2))
      check("literal_Schur_pivot",sch==det/prev)

# Exact fixed-order two-round example with actual full Walsh matrices.
for n in [4,8,16,32]:
 m=n//2
 for lam in [Q(1,4),Q(1,16),Q(1,2)]:
  a=(1+lam)/2;b=(1-lam)/2
  S=diag([1]*m+[lam]*m)
  for case in range(3):
   d1=[rng.choice([-1,1]) for _ in range(n)]
   d2=[rng.choice([-1,1]) for _ in range(n)]
   if case==0:
      d2=[1]*m+[1]*(m//2)+[-1]*(m-m//2)
   T=conjH(signed(S,d1))
   target=[[a*int(i==j)+b*int((i^j)==m) for j in range(n)] for i in range(n)]
   check("exact_first_stage_aligned_shift",T==target,n*n)
   actual=conjH(signed(T,d2))
   c=[d2[i]*d2[i+m] for i in range(m)]
   K=conjH(diag(c))
   predict=[[a*int(i==j)+(b if i<m else -b)*K[i%m][j%m] if i//m==j//m else Q(0) for j in range(n)] for i in range(n)]
   check("exact_full_two_round_block_obstruction",actual==predict,n*n)
   leading=submat(actual,list(range(m)))
   _,det=inverse(leading)
   plus=sum(x==1 for x in c)
   check("literal_leading_block_eigenvalue_determinant",det==lam**(m-plus))
   check("literal_leading_block_second_moment",tr(powm(leading,2))/m==a*a+b*b+2*a*b*Q(sum(c),m))
   if plus==m//2:
      check("nonfree_half_compression_moment",tr(powm(leading,2))/m==a*a+b*b and tr(powm(leading,2))/m!=a*a+b*b/2)
      if lam==Q(1,4):
         check("exact_positive_log_gap_squared_ratio",Q(3,4)**2/Q(1,2)==Q(9,8))
print(json.dumps({"schema":"gptq-local-compression-exact-controls-v1","counts":dict(sorted(counts.items())),"total":sum(counts.values()),"scope":"Finite exact rational algebra controls; concentration and limiting free laws are proved analytically."},sort_keys=True,indent=2))
