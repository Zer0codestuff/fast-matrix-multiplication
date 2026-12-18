"""Compress exact term recombination through rank objective and all local affine consequences."""
from fmm_a153_exact_term_pool import *
from functools import lru_cache

def reduce(B,x):
    while x>1:
       y=x&~1;i=(y&-y).bit_length()-1
       if i not in B:break
       x^=B[i]
    return x
def add(B,x):
    x=reduce(B,x)
    if x==1:return -1
    if not x:return 0
    q=x&~1;k=(q&-q).bit_length()-1;B[k]=x
    return 1
def full_reduce(B,x):
    for i,b in sorted(B.items()):
       if x>>i&1:x^=b
    return x
def reduce_rows(E,G):
    for W,rhs in E:
        N=Counter()
        for i,c in W:
            m=G[i];s=m&1
            if s:rhs-=c;c=-c
            m^=s
            if m:N[m]+=c
        yield [(m,n) for m,n in sorted(N.items()) if n],rhs
@lru_cache(maxsize=16384)
def hull(co,rhs):
    n=len(co);p0=None;B=[]
    for x in range(1<<n):
       v=sum(c*((x>>i)&1) for i,c in enumerate(co))
       if v!=rhs:continue
       if p0 is None:p0=x
       else:B.append(x^p0)
    if p0 is None:return None
    S={}
    for b in B:
       while b:
          i=(b&-b).bit_length()-1
          if i not in S:S[i]=b;break
          b^=S[i]
    C=[]
    for j in range(n):
       if j in S:continue
       z=1<<j
       for i,v in sorted(S.items(),reverse=True):
          if (v&z).bit_count()%2:z^=1<<i
       C.append((z,(z&p0).bit_count()%2))
    assert all(not ((z&x).bit_count()%2) for z,v in C for x in B)
    return C
def consequences(E,G):
    H=[];Z=[];t0=[]
    for _ in range(9):
       B={};Z=[];q=0
       for i,(W,rhs) in enumerate(reduce_rows(E,G)):
           if not W:
              if rhs:return None,None,H
              continue
           Z.append((W,rhs));q+=1
           if len(W)>8:continue
           co=tuple(n for m,n in W);P=hull(co,rhs)
           if P is None:return None,None,H
           for z,r in P:
              m=r
              for j,(u,v) in enumerate(W):
                 if z>>j&1:m^=u
              w=add(B,m)
              if w<0:return None,None,H
              if w:t0.append((i,z,r))
       H.append(dict(rows=q,extra_linear_constraints=len(B)))
       if not B:break
       G=[full_reduce(B,w) for w in G]
    return G,Z,H
def count_bound(G):
    H=Counter();L=0
    for s in G:
        if s&1:L+=1;H[s^1]-=1
        else:H[s]+=1
    return L+sum(min(0,v) for w,v in H.items() if w),L,H
def solve(S,sh,budget,targ):
    C,Z,E=build(S,sh);L,G=parity(E,len(Z));rank=targ-len(C);t=time.monotonic()
    Q=dict(sources=[len(v) for v in S],fixed_intersection=len(C),mutable_products=len(Z),equations=len(E),
         parity_free_dimension=len(L),target_total_rank=targ)
    G,W,H=consequences(E,G);Q['affine_consequence_steps']=H
    if G is None:Q['status']='unsat';Q['reason']='exact row truth-table affine consequences inconsistent';return Q,None
    lower,cost0,cost=count_bound(G);Q['integral_recombination_lower_bound']=lower+len(C)
    Q['nonconstant_cost_masks']=sum(i!=0 and w!=0 for i,w in cost.items())
    if lower>rank:
         Q['status']='unsat';Q['reason']='weighted complementary parity masks';return Q,None
    variables=sorted(set(j for w in G for j in range(1,w.bit_length()) if w>>j&1));Q['final_parity_dimension']=len(variables)
    s=z3.Solver();s.set(timeout=budget*1000)
    B={i:z3.Bool(f'x{i}') for i in variables};N={}
    def expr(g):
       if g in N:return N[g]
       X=[]
       for i in variables:
          if g>>i&1:X.append(B[i])
       z=z3.BoolVal(bool(g&1))
       for v in X:z=z3.Xor(z,v)
       N[g]=z;return z
    for row,rhs in W:
       P=[]
       for m,v in row:
           if v<0:rhs-=v;P.append((z3.Not(expr(m)),-v))
           else:P.append((expr(m),v))
       s.add(z3.PbEq(P,rhs))
    rhs=rank-cost0;P=[]
    for m,c in cost.items():
       if not m or not c:continue
       if c<0:rhs-=c;P.append((z3.Not(expr(m)),-c))
       else:P.append((expr(m),c))
    s.add(z3.PbLe(P,rhs) if P else z3.BoolVal(rhs>=0))
    status=s.check();Q.update(method='exact pseudo-Boolean after affine consequences',status=str(status))
    if status==z3.sat:
       m=s.model();w=1+sum(1<<i for i,v in B.items() if z3.is_true(m.eval(v,model_completion=True)))
       P=[(g&w).bit_count()%2 for g in G]
       assert sum(P)<=rank and all(sum(P[i]*w for i,w in z)==c for z,c in E)
       return Q,[w for w,_ in sorted(C)]+[w for p,(w,_) in zip(P,Z) if p]
    if status==z3.unknown:Q['reason_unknown']=s.reason_unknown()
    return Q,None
def main():
  import argparse
  p=argparse.ArgumentParser()
  p.add_argument('output',type=Path);p.add_argument('inputs',nargs='+',type=Path)
  p.add_argument('--seconds',type=int,default=10);p.add_argument('--target',type=int,default=313)
  p.add_argument('--prefixes',action='store_true');a=p.parse_args()
  T=[srcdata(x) for x in a.inputs];sh=T[0][0];assert all(h==sh for h,w in T)
  S=[ pack(w) for h,w in T];L=[];f=None
  groups=[]
  if a.prefixes:groups += [[0,i] for i in range(1,min(5,len(S)))]
  groups += [list(range(len(S)))]
  for indices in groups:
      R,Z=solve([S[i] for i in indices],sh,a.seconds,a.target);R['members']=[str(a.inputs[i]) for i in indices]
      L.append(R);print(R,flush=True)
      if Z:
         from fmm_a03_targeted_flips import render
         W=[(u,v,tuple(q*x for x in w)) for (u,v,w),q in Z];f=a.output.with_name(a.output.stem+'-FULL-scheme.json');render(sh,W,f);break
  with a.output.open('x') as q:json.dump(dict(format=sh,results=L,explicit_full=f and str(f),scope='Exact recombination of existing integer products of the listed finite sources, with terms in their common intersection held fixed.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
