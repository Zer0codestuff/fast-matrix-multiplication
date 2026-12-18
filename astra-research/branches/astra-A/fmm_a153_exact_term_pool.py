"""Recombine full integral FMM products across native and exact rank-314 orbit maps."""
from fmm_a01_extract import *
from pathlib import Path
from itertools import product
from random import Random
import z3

def srcdata(p):
    if p.suffix=='.json':return data(p)
    L=p.read_text().split();m,n,p0,R=map(int,L[:4]);D=[m*n,n*p0,p0*m];i=4;Q=[[] for _ in range(R)]
    for d in D:
      for r in range(R):
       Q[r].append(tuple(map(F,L[i:i+d])));i+=d
    assert i==len(L)
    return (m,n,p0),Q
def term(t):
    from fmm_a26_integral_smith_basis import primitive
    T=[primitive(x) for x in t];q=F(1)
    for v,z in T:q*=z
    assert q.denominator==1
    return tuple(tuple(map(int,z[0])) for z in T),int(q)
def sp(t,shape):
    (u,v,w),c=t;m,n,p=shape;yz=n*p;zx=p*m
    return [((i*yz+j)*zx+k,c*a*b*d) for (i,a),(j,b),(k,d) in product(*[[(i,v) for i,v in enumerate(x) if v] for x in (u,v,w)])]
def pack(Z):
    R=Counter(term(t) for t in Z)
    return {(r,i) for r,n in R.items() for i in range(n)}

def build(S,sh):
    basis=sorted(set.union(*S));common=set.intersection(*S)
    Q=[t for t in basis if t not in common];m,n,p=sh;E=defaultdict(int)
    for i,j,k in product(range(m),range(n),range(p)):E[((i*n+j)*n*p+j*p+k)*p*m+k*m+i]=1
    for t,_ in common:
        for i,b in sp(t,sh):E[i]-=b
    W=defaultdict(list)
    for i,(t,h) in enumerate(Q):
        for j,c in sp(t,sh):W[j].append((i,c))
    eq=[]
    for i in set(W)|set(k for k,w in E.items() if w):
        v=tuple(W[i]);rhs=E[i]
        if v:eq.append((v,rhs))
        else:assert not rhs
    eq=sorted(set(eq))
    # Every source remains a legal model; catch format or gauge mistakes.
    for SS in S:
        A=[int(t in SS) for t in Q]
        assert all(sum(A[i]*c for i,c in z)==p for z,p in eq)
    return common,Q,eq

def parity(eq,n):
    R={}
    for s,rhs in eq:
        w=rhs%2
        for i,z in s:
            if z%2:w^=1<<(i+1)
        while w>1:
            v=w&~1;i=(v&-v).bit_length()-1
            if i not in R:R[i]=w;break
            w^=R[i]
        else:assert not w
    F0=[i for i in range(1,n+1) if i not in R]
    G={i:1<<j for j,i in enumerate(F0,1)};G[0]=1
    for i,w in sorted(R.items(),reverse=True):
        w^=1<<i;m=0
        while w:
           v=w&-w;w^=v;m^=G[v.bit_length()-1]
        G[i]=m
    return F0,[G[i] for i in range(1,n+1)]
def solve(S,sh,budget,targ):
    C,Z,E=build(S,sh);L,G=parity(E,len(Z));rank=targ-len(C);t=time.monotonic()
    Q=dict(sources=[len(v) for v in S],fixed_intersection=len(C),mutable_products=len(Z),equations=len(E),
         parity_free_dimension=len(L),target_total_rank=targ)
    if len(L)<=17:
       limit=1<<len(L);n=0;good=0;P=None
       for j in range(limit):
          a=(j<<1)|1;X=[(a&w).bit_count()%2 for w in G];n+=1
          if sum(X)>rank:continue
          good+=1
          if all(sum(X[i]*v for i,v in z)==c for z,c in E):P=X;break
          if (j%256==0 and time.monotonic()-t>budget):break
       Q.update(method='exact parity solution enumeration',examined=n,below_target_in_parity=good,
                status='sat' if P is not None else 'unsat' if n==limit else 'partial')
    else:
       s=z3.Solver();s.set(timeout=budget*1000)
       B=[z3.Bool(f'x{i}') for i in range(len(Z))]
       for W,rhs in E:
          V=[]
          for i,c in W:
             if c<0:rhs-=c;V.append((z3.Not(B[i]),-c))
             else:V.append((B[i],c))
          s.add(z3.PbEq(V,rhs))
       s.add(z3.PbLe([(v,1) for v in B],rank))
       v=s.check();Q.update(method='exact pseudo-Boolean',status=str(v));P=None
       if v==z3.sat:
          b=s.model();P=[int(z3.is_true(b.eval(x,model_completion=True))) for x in B]
       elif v==z3.unknown:Q['reason_unknown']=s.reason_unknown()
    if P is not None:
       assert sum(P)<=rank and all(sum(P[i]*w for i,w in z)==c for z,c in E)
       return Q,[w for w,_ in sorted(C)]+[w for p,(w,_) in zip(P,Z) if p]
    return Q,None
def main():
  import argparse
  p=argparse.ArgumentParser()
  p.add_argument('output',type=Path);p.add_argument('inputs',nargs='+',type=Path)
  p.add_argument('--seconds',type=int,default=30);p.add_argument('--target',type=int,default=313)
  p.add_argument('--prefixes',action='store_true');a=p.parse_args()
  T=[srcdata(x) for x in a.inputs];sh=T[0][0];assert all(h==sh for h,w in T)
  S=[ pack(w) for h,w in T];L=[];f=None
  groups=[]
  if a.prefixes:
      groups += [[0,i] for i in range(1,min(4,len(S)))]
      if len(S)>4:groups += [list(range(min(6,len(S))))]
  groups += [list(range(len(S)))]
  for indices in groups:
      R,Z=solve([S[i] for i in indices],sh,a.seconds,a.target);R['members']=[str(a.inputs[i]) for i in indices]
      L.append(R);print(R,flush=True)
      if Z:
         from fmm_a03_targeted_flips import render
         W=[(u,v,tuple(q*x for x in w)) for (u,v,w),q in Z];f=a.output.with_name(a.output.stem+'-FULL-scheme.json');render(sh,W,f);break
  with a.output.open('x') as q:json.dump(dict(format=sh,results=L,explicit_full=f and str(f),scope='Exact recombination of existing integer products of the listed finite sources, with terms in their common intersection held fixed.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
