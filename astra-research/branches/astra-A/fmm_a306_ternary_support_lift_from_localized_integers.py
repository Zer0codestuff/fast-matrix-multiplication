"""Complete ternary sign-lift check for a fixed binary matrix multiplication support."""
from pathlib import Path
from itertools import product
import argparse,json,math,subprocess,time
from fractions import Fraction
import numpy as np
import z3
from fmm_a288_independent_binary_pair_fiber_audit import inds
from collections import defaultdict, Counter

def xor(xs):
 return z3.BoolVal(False) if not xs else xs[0] if len(xs)==1 else z3.Xor(xs[0],xor(xs[1:]))

def main():
 p=argparse.ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('target',type=Path);p.add_argument('out',type=Path);p.add_argument('--fixed-w',action='store_true');p.add_argument('--seconds',type=int,default=80);p.add_argument('--count',type=int,default=1);p.add_argument('--prefer-local',action='store_true');a=p.parse_args();Z=json.loads(a.seed.read_bytes());T=json.loads(a.target.read_bytes());R=Z['m'];dim=[len(Z[k][0]) for k in 'uvw'];B=defaultdict(list);start=time.monotonic();
 t=np.einsum('ri,rj,rk->ijk',*(np.array(T[k],dtype=np.int64) for k in 'uvw'),optimize=False);X=[];n=0
 for r,rows in enumerate(zip(*(Z[k] for k in 'uvw'))):
    N=[[Fraction(w) for w in v] for v in rows];assert all(w.denominator&1 for v in N for w in v);s=[[(j,0 if w>0 else 1) for j,w in enumerate(v) if w.numerator&1] for v in N];assert all(s);H=[[] for _ in range(3)]
    for k,S in enumerate(s):
       for i,(j,w) in enumerate(S):
          if a.fixed_w and k==2:x=w
          elif i==0 and (k==0 or (not a.fixed_w and k==1)):
             ref=T['uvw'[k]][r][j];x=int(ref<0) if ref else w
          else:n+=1;x=1<<n
          H[k].append((j,x));
    for (i,u),(j,v),(k,w) in product(*H):B[i,j,k].append(u^v^w)
    X.append(H)
 A={};F0=[];parity_proof=None
 for l,V in sorted(B.items()):
    d=len(V)-int(t[l]);assert d>=0 and d%2==0;m=d//2;e=m&1
    for v in V:e^=v
    e0=e;h=0
    while e>>1:
       w=e&~1;j=(w&-w).bit_length()-1
       if j not in A:A[j]=(e,h^(1<<len(F0)));F0.append((l,e0));break
       d0,c=A[j];e^=d0;h^=c
    else:
       if e&1:
          ids=[F0[j] for j in inds(h)]+[(l,e0)];c=0
          for _,y in ids:c^=y
          assert c==1;parity_proof=[[list(k),hex(v)] for k,v in ids];break
 common=dict(source=str(a.seed),target=str(a.target),fixed_w=a.fixed_w,sign_variables=n,parity_equation_rank=len(A),parity_conflict=parity_proof)
 print(dict(sign_variables=n,parity_rank=len(A),contradiction_len=0 if parity_proof is None else len(parity_proof),elapsed=time.monotonic()-start),flush=True)
 if parity_proof:
    with a.out.open('x') as q:json.dump(dict(**common,status='unsat-parity',scope='No ternary lift exists on this exact binary support; parity certificate derived from sign-count equations, with literal W signs fixed only if indicated.'),q,indent=2);q.write('\n')
    return
 free=sorted(set(range(1,n+1))-A.keys());D={0:1}|{i:1<<j for j,i in enumerate(free,1)}
 for i,(d,c) in sorted(A.items(),reverse=True):
    z=0
    for j in inds(d^(1<<i)):z^=D[j]
    D[i]=z
 def sub(y):
    z=0
    for j in inds(y):z^=D[j]
    return z
 B={q:[sub(v) for v in w] for q,w in B.items()};S=z3.Solver();bv=[z3.Bool('z'+str(i)) for i in range(len(free)+1)];alias={0:z3.BoolVal(False),1:z3.BoolVal(True)}
 def term(m):
    if m not in alias:
       if m&1:v=z3.Not(term(m^1))
       else:v=xor([bv[i] for i in inds(m)])
       alias[m]=v
    return alias[m]
 constraints={};nconst=0
 for r,V in B.items():
    h=(len(V)-int(t[r]))//2;C=Counter(V);h-=C[1];C.pop(0,None);C.pop(1,None)
    for q in sorted(v for v in C if (v&1)==0 and (v^1) in C):
       u=min(C[q],C[q^1]);C[q]-=u;C[q^1]-=u;h-=u
    V=tuple(sorted((b,m) for b,m in C.items() if m))
    if not V:
       assert h==0;nconst+=1
    else:
       if V in constraints and constraints[V]!=h:S.add(z3.BoolVal(False))
       constraints[V]=h
 for V,h in constraints.items():S.add(z3.PbEq([(term(b),m) for b,m in V],h))
 ans=[];status=None;optlog=[];best_bound=None
 if a.prefer_local:
    J=[];A1=[T[k] for k in 'uvw'];
    for r,H in enumerate(X):
       terms=[];mandatory=False
       for k,x in enumerate(H):
          R0=A1[k][r]
          if {j for j,v in x}!={j for j,v in enumerate(R0) if v}:mandatory=True;break
          terms.extend([term(sub(v))!=z3.BoolVal(R0[j]<0) for j,v in x]);
       z=z3.BoolVal(True) if mandatory else z3.Or(terms);J.append((z,1))
    lower=sum(z3.is_true(v) for v,_ in J);upper=R
    fixedJ=[(z,n) for z,n in J if not(z3.is_true(z) or z3.is_false(z))]
    for b in range(lower,min(R,lower+48)+1):
       ttl=a.seconds-(time.monotonic()-start)
       if ttl<=0:break
       S.push();S.add(z3.PbLe(fixedJ,b-lower));S.set(timeout=int(min(10,ttl)*1000));st=S.check();S.pop();optlog.append([b,str(st)]);print(dict(bound=b,status=str(st),elapsed=time.monotonic()-start),flush=True)
       if st==z3.sat:S.add(z3.PbLe(fixedJ,b-lower));best_bound=b;break

 for _ in range(a.count):
    ttl=a.seconds-(time.monotonic()-start)
    if ttl<=0:break
    S.set(timeout=int(ttl*1000));st=S.check();status=str(st)
    if status!='sat':break
    W=S.model();u=1+sum(1<<j for j in range(1,len(free)+1) if z3.is_true(W.eval(bv[j],model_completion=True)));L=[np.zeros((R,g),dtype=np.int64) for g in dim]
    for r,H in enumerate(X):
       for k,x in enumerate(H):
          for j,v in x:L[k][r,j]=1-2*((sub(v)&u).bit_count()%2)
    assert np.array_equal(t,np.einsum('ri,rj,rk->ijk',*L,optimize=False));f=a.out.with_name(a.out.stem+f'-TERNARY-EXACT-{len(ans)}.json')
    with f.open('x') as q:json.dump(dict(n=Z['n'],m=R,**{k:v.tolist() for k,v in zip('uvw',L)}),q,separators=(',',':'));q.write('\n')
    ans.append(str(f));S.add(z3.Or([v!=W.eval(v,model_completion=True) for v in bv[1:]]));
 with a.out.open('x') as q:json.dump(dict(**common,free_sign_bits=len(free),locality_optimization=optlog,locality_bound=best_bound,distinct_nontrivial_sign_count_constraints=len(constraints),constant_rows=nconst,status=status,ternary_exact=ans,scope='All ternary sign assignments on the exact binary support, with chosen signs fixing product gauge only. Entire tensor checked over Z for each answer. W literal signs optional.'),q,indent=2);q.write('\n')
 print(dict(free=len(free),constraints=len(constraints),status=status,answers=ans,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
