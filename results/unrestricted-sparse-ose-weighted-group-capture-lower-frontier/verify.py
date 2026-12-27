#!/usr/bin/env python3
"""Exact arithmetic checks of the physical weighted capture proof."""
from fractions import Fraction as F
from itertools import combinations
from math import ceil, floor, comb
import random,json
from collections import Counter
C=Counter()
zero=(F(0),F(0))
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def mul(x,y): return(x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def conj(x): return (x[0],-x[1])
def abs2(x): return x[0]*x[0]+x[1]*x[1]
def norm(col): return sum(map(abs2,col.values()),F(0))
def reinner(x,y): return sum((mul(conj(v),y.get(j,zero))[0] for j,v in x.items()),F(0))
def image(cols,j,J):
    y={}
    for i in J:
        xi=conj(cols[i][j])
        for h,val in cols[i].items():
            y[h]=add(y.get(h,zero),mul(xi,val))
    return norm(y)
def shifted_on(cols,j,J,b):
    return image(cols,j,J)-b*sum(abs2(cols[i][j]) for i in J)
def greedy_group(cols,good,k,b):
    closed=[]; tail=F(0); total=F(0)
    for j in range(k):
        G=[];W=F(0)
        for i in good:
            if j not in cols[i]: continue
            w=abs2(cols[i][j]); assert 0<w<=b
            W+=w;total+=w;G.append(i)
            if W>2*b:
                assert W<=3*b
                closed.append((j,tuple(G),W)); G=[];W=F(0)
        assert W<=2*b
        tail+=W
    assert total==tail+sum(g[2] for g in closed)
    assert tail<=2*b*k
    return closed
def choose_short(cols,j,G,W,a,b,do_exhaustive):
    m=len(G);tau=(b-a)/b
    t=min(m,floor(tau*(m-1))+2)
    assert m>=3 and 2<=t<=m
    weights=[abs2(cols[i][j]) for i in G]
    assert sum(weights)==W
    Y=[{h:mul(conj(cols[i][j]),v) for h,v in cols[i].items()} for i in G]
    diag=[norm(y)-b*w for y,w in zip(Y,weights)]
    pair={(i,l):2*reinner(Y[i],Y[l]) for i in range(m) for l in range(i+1,m)}
    D=sum(diag); off=sum(pair.values())
    assert D>=(a-b)*W
    assert off>=W*(W-b)
    assert shifted_on(cols,j,G,b)==D+off
    assert image(cols,j,G)>=W*W
    C['physical_full_groups']+=1
    val=F(t,m)*D+F(t*(t-1),m*(m-1))*off
    lb=W*F(t,m)*(a-b+F(t-1,m-1)*(W-b))
    assert val>=lb>0
    # Finite conditional-expectation extraction of literal small subset.
    def score(A,R,q):
        A=set(A);R=set(R);d=len(R)
        assert 0<=q<=d
        z=sum(diag[i] for i in A)
        if q: z+=F(q,d)*sum(diag[i] for i in R)
        for (i,l),v in pair.items():
            if i in A and l in A: z+=v
            elif (i in A and l in R) or (l in A and i in R):
                if q:z+=F(q,d)*v
            elif i in R and l in R and q>=2:z+=F(q*(q-1),d*(d-1))*v
        return z
    A=[];R=list(range(m)); assert score(A,R,t)==val
    for q in range(t,0,-1):
        choices=[(score(A+[i],[z for z in R if z!=i],q-1),i) for i in R]
        assert sum(z[0] for z in choices)/len(choices)==score(A,R,q)
        v,i=max(choices)
        assert v>=val
        A.append(i);R.remove(i);val=v
        C['conditional_expectation_steps']+=1
    J=tuple(G[i] for i in A)
    assert shifted_on(cols,j,J,b)==val>0
    C['actual_short_witnesses']+=1
    if do_exhaustive and comb(m,t)<=250:
        allvals=[]
        for ids in combinations(range(m),t):
            p=sum(diag[i] for i in ids)+sum(pair[i,l] for i,l in combinations(ids,2))
            f=shifted_on(cols,j,tuple(G[i] for i in ids),b)
            assert p==f
            allvals.append(f)
            C['physical_subset_quadratics']+=1
        assert sum(allvals)/len(allvals)==F(t,m)*D+F(t*(t-1),m*(m-1))*off
        assert max(allvals)>=val
        C['exact_subset_expectations']+=1
    return J
rng=random.Random(58291)
profiles=[(F(1),),(F(3,5),F(4,5)),(F(2,3),F(2,3),F(1,3)),(F(1,2),)*4]
phases=[(F(1),F(0)),(-F(1),F(0)),(F(0),F(1)),(F(0),-F(1))]
for k in (4,5,8):
  for eps in (F(1,8),F(1,50),F(1,250)):
    a=(1-eps)**2;b=(1+eps)**2;tau=(b-a)/b
    N=ceil(32*b*k/a);cols=[]
    for i in range(N):
        pr=profiles[rng.randrange(len(profiles))]
        loc=rng.sample(range(k),len(pr)); scale=1+eps*F(rng.randrange(-1,2),2)
        if i%29==0:scale=F(1,10)
        if i%37==0:scale=F(4)
        col={j:mul((v*scale,F(0)),phases[rng.randrange(4)]) for j,v in zip(loc,pr)}
        assert norm(col)==scale*scale
        cols.append(col)
    s=max(1,ceil(F(sum(map(len,cols)),N)))
    good=[i for i in range(N) if a<=norm(cols[i])<=b and len(cols[i])<=4*s]
    assert len(good)>=N/4
    groups=greedy_group(cols,good,k,b)
    assert len(groups)>=2*k
    assert sum(len(G) for j,G,W in groups)<=4*s*N
    L=ceil(F(4*s*N,k));H=floor(tau*(L-1))+2
    assert H<=2+4*(32*b/a+1)*tau*s
    retained=[g for g in groups if len(g[1])<=L]
    assert len(retained)>=k
    cnt=Counter(i for j,G,W in retained for i in G)
    assert max(cnt.values(),default=0)<=4*s
    witnesses=[]
    for idx,(j,G,W) in enumerate(retained):
        J=choose_short(cols,j,G,W,a,b,idx%5==1)
        assert len(J)<=H
        witnesses.append(set(J))
    C['physical_matrix_cases']+=1
    cnt=Counter(i for J in witnesses for i in J)
    assert max(cnt.values(),default=0)<=4*s
    active=list(witnesses);pool=[]
    while active:
        J=active[0];before=len(active);pool.append(J)
        active=[G for G in active if not G&J]
        assert before-len(active)<=4*s*H
    assert len(pool)*4*s*H>=k
    assert sum(map(len,pool))==len(set().union(*pool))
    C['disjoint_witness_packs']+=1
# Exact hypergeometric capture/negative covariance in all small shapes.
def pcap(N,r,t):
    return F(comb(N-t,r-t),comb(N,r)) if t<=r else F(0)
for N in range(3,42):
    for r in range(1,N+1):
      for t in range(1,min(6,r)+1):
        p=pcap(N,r,t)
        if 2*t<=r: assert p>=F(r,2*N)**t
        for u in range(1,min(6,N-t)+1):
            pu=pcap(N,r,u);joint=pcap(N,r,t+u)
            assert joint<=p*pu
            C['exact_hypergeometric_pairs']+=1
# Explicit uniform enumeration verifies capture, variance and second-moment probability.
for N in range(4,12):
  for r in range(2,N+1):
    for sz in (1,2,3):
      groups=[set(range(i,i+sz)) for i in range(0,N-sz+1,sz)]
      if not groups:continue
      counts=[]
      for X in combinations(range(N),r):
        x=set(X); counts.append(sum(G<=x for G in groups))
      E=F(sum(counts),len(counts));E2=F(sum(z*z for z in counts),len(counts))
      P=F(sum(z>0 for z in counts),len(counts))
      assert E==len(groups)*pcap(N,r,sz)
      assert E2-E*E<=E
      assert P>=E/(1+E)
      C['enumerated_uniform_subsets']+=len(counts)
      C['exact_capture_moments']+=1
# Additional actual general complex phase overlaps in a common-coordinate full group.
for m in range(3,13):
  for eps in (F(1,8),F(1,40),F(1,200)):
      a=(1-eps)**2;b=(1+eps)**2
      cols=[]
      for i in range(m):
          # Common row mass, arbitrary correlated second/third rows and phases.
          cols.append({0:mul((F(4,5),F(0)),phases[i%4]),
                       1+(i%2):mul((F(3,5),F(0)),phases[(i*i+i)%4])})
      W=F(16*m,25)
      if W>2*b:
        choose_short(cols,0,tuple(range(m)),W,a,b,True)
        C['severe_common_support_groups']+=1
print(json.dumps(dict(sorted(C.items())),sort_keys=True,indent=2))
