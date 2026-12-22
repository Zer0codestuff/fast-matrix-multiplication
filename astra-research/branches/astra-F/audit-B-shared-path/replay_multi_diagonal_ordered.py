#!/usr/bin/env python3
"""Independent audit of multi-diagonal §1 and both dense routings."""
from collections import Counter
import json
from pathlib import Path
from random import Random

def linear(forms):
 r=Counter()
 for mon, sign in forms: r[mon]+=sign
 return {m:s for m,s in r.items() if s}

def mul(a,b):
 return linear((((x,y),s*t) for x,s in a.items() for y,t in b.items()))

def term(factors):
 return {(idx,leg): sign for idx,leg,sign in factors}

def zeroed(t):
 return {m:s for m,s in t.items() if s}

def private(R,C,k):
 return mul(term((r,0,1) for r in R),term((c,0,1) for c in C)), [
     mul(term((r,int(i==j),1) for j,r in enumerate(R)),
         term((c,int(i==j),1-2*int(i==j)) for j,c in enumerate(C)))
     for i in range(k)]

def gates(r,c):
 return [mul(term([(r,0,1),(r,1,-1)]),term([(c,0,1)])),
         mul(term([(r,0,1)]),term([(c,0,1),(c,1,1)]))]

def goal(r,c):
 return {((r,0),(c,0)):1,((r,1),(c,1)):1}

def coefficients(R,C):
 P0,Ps=private(R,C,len(R))
 for i,(r,c) in enumerate(zip(R,C)):
  f=Counter(P0);f.subtract(Ps[i]);raw=set(f)
  for j,(s,d) in enumerate(zip(R,C)):
   if j==i: continue
   h0,*_=gates(r,d)
   _,h1=gates(s,c)
   f.subtract(h0);f.subtract(h1)
  assert zeroed(f)==goal(r,c)
  yield len(raw)

# F9 = F3[j]/(j^2+1), written 0,…,8. No dependence on B's field code.
def plus(a,b): return ((a+b)%3)+3*((a//3+b//3)%3)
def neg(a): return (-(a%3))%3+3*((-(a//3))%3)
def sub(a,b): return plus(a,neg(b))
def prod(a,b):
 x,y=a%3,a//3; u,v=b%3,b//3
 return (x*u-y*v)%3+3*((x*v+y*u)%3)
def norm(a): return (a%3*a%3+(a//3)**2)%3
def f(a): return neg(prod(prod(a,a),a))
def field_inv(a): return next(b for b in range(1,9) if prod(a,b)==1)
F=range(9);V=range(3)
units=[s for s in F if norm(s)==1]
def choices(t,s):
 return {plus(t,prod(f(s),v)) for v in (1,2)}
S=min(({j for j in F if key>>j&1} for key in range(512) if all(
 any(all(key>>j&1 for j in choices(t,s)) for s in units) for t in F)),
 key=len)
L=[]
for t in F:
 s=next(s for s in units if choices(t,s)<=S)
 c=prod(f(s),field_inv(s))
 rem=set(F)
 while rem:
  a0=min(rem)
  AA=[plus(a0,prod(s,v)) for v in V]
  rem.difference_update(AA)
  xx=[plus(f(a),t) for a in AA]
  n=sub(xx[0],prod(c,a0))
  assert [plus(prod(c,a),n) for a in AA]==xx
  for beta in F:
   b=[sub(sub(beta,prod(n,a)),prod(2,prod(c,prod(a,a)))) for a in AA]
   L.append((AA,xx,b))

def mm(x,y):
 return (x[0]*y[0]+x[1]*y[2],x[0]*y[1]+x[1]*y[3],x[2]*y[0]+x[3]*y[2],x[2]*y[1]+x[3]*y[3])
def combine(x,y,s=1): return tuple(a+s*b for a,b in zip(x,y))
def scaled(s,M): return tuple(s*x for x in M)
def lin_eval(Q,data):
 v=(0,)*4
 for (key,j),s in Q.items(): v=combine(v,data[key][j],s)
 return v
def eval_product(a,b,X,Y): return mm(lin_eval(a,X),lin_eval(b,Y))

def all_outputs(offsets):
 phys=set(); routing=Counter(); values={}; misuse=0; raw_n=0
 gen=Random(6207)
 X={(a,b):[tuple(gen.randint(-4,4) for _ in range(4)) for leg in range(2)] for a in F for b in F}
 Y={(x,y):[tuple(gen.randint(-4,4) for _ in range(4)) for leg in range(2)] for x in F for y in F}
 for tau in offsets:
  for AA,xx,bb in L:
   yy=[plus(plus(prod(a,x),b),tau) for a,b,x in zip(AA,bb,xx)]
   R=list(zip(AA,bb)); C=list(zip(xx,yy))
   assert len(set(R))==len(set(C))==3
   raw_n+=sum(coefficients(R,C))
   p0=eval_product(term((r,0,1) for r in R),term((c,0,1) for c in C),X,Y)
   for i,(r,c) in enumerate(zip(R,C)):
    assert (r,c) not in phys
    phys.add((r,c))
    a,b=r; x,y=c
    assert sub(sub(y,prod(a,x)),b)==tau
    pi=eval_product(term((a,int(i==j),1) for j,a in enumerate(R)),
                    term((b,int(i==j),1-2*int(i==j)) for j,b in enumerate(C)),X,Y)
    v=combine(p0,pi,-1); bad=v; keys=set()
    for j in range(len(R)):
     if i==j: continue
     for r0,c0,h in ((r,C[j],0),(R[j],c,1)):
      assert sub(c0[0],f(r0[0])) in S
      assert sub(sub(sub(c0[1],prod(r0[0],c0[0])),r0[1]),tau)==1
      key=(r0,c0,h); assert key not in keys;keys.add(key)
      routing[key]+=1
      a0,b0=(combine(*X[r0],-1),Y[c0][0]) if h==0 else (X[r0][0],combine(*Y[c0]))
      candidate=mm(a0,b0)
      if key in values: assert values[key]==candidate
      else: values[key]=candidate
      v=combine(v,values[key],-1)
      bad=combine(bad,mm(b0,a0),-1)
    target=combine(mm(X[r][0],Y[c][0]),mm(X[r][1],Y[c][1]))
    assert v==target
    misuse+=bad!=target
 expected={((a,b),(x,y)) for (a,b,x,y) in __import__('itertools').product(F,repeat=4)
           if sub(sub(y,prod(a,x)),b) in offsets}
 assert phys==expected
 return dict(outputs=len(phys),raw_coefficients=raw_n,banks=len(values),routings=sum(routing.values()),
             cross_pair_also_desired_output=len(set((r,c) for r,c,h in values)&phys),
             repeated_keys=sum(n>1 for n in routing.values()),max_reuse=max(routing.values()),
             switched_multiplication_detected=misuse,pool_types=sorted(S))

# §B's ternary k=3, field F27. Only the embedded F3 scalars ±1 occur.
def digits(a): return (a%3,a//3%3,a//9)
def add27(a,b): return sum((x+y)%3*3**i for i,(x,y) in enumerate(zip(digits(a),digits(b))))
def neg27(a): return sum((-x)%3*3**i for i,x in enumerate(digits(a)))
def p2(a,b): return tuple(add27(x,y) for x,y in zip(a,b))
def n2(a): return tuple(neg27(x) for x in a)
def grid():
 from itertools import product
 G=list(product(range(27),repeat=2))
 S={v for v in G if 0 in v}
 diffs=set()
 for t in G:
  s=(neg27(t[0]),t[1]) if t!=(0,0) else (1,0) # lambdas (1,-1)
  assert s!=(0,0)
  V=((0,0),s,n2(s))
  rem=set(G); count=0
  for a in G:
   if a not in rem: continue
   R=[p2(a,v) for v in V]
   assert len(set(R))==3 and set(R)<=rem
   rem.difference_update(R)
   C=[p2(r,t) for r in R]
   count+=len(R)
   for i,r in enumerate(R):
    for j,c in enumerate(C):
     d=p2(c,n2(r))
     if i==j: assert d==t
     else: assert d in S
   diffs.add(t)
  assert not rem and count==len(G)
 assert len(diffs)==729
 n=len(G); priv=4*n*n//3
 return dict(rows=n,dense_outputs=n*n,pool_types=len(S),private_products=priv,
             bank_product_upper=2*n*len(S),total_upper=priv+2*n*len(S))

res={'tape':{k:sum(coefficients(list(range(k)),list(reversed(range(k))))) for k in (1,2,3,9,27)},
     'affine_F9':all_outputs((0,)),'dense_F9_all_offsets':all_outputs(tuple(F)),
     'explicit_dense_F27_squared':grid()}
print(json.dumps(res,sort_keys=True))
Path(__file__).with_name('replay_multi_diagonal_ordered_result.json').write_text(json.dumps(res,indent=2)+'\n')
