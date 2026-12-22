#!/usr/bin/env python3
"""Independent §1 C892 replay in free ordered variables and M2(Z)."""
from itertools import product
from pathlib import Path
from collections import Counter
import json
from random import Random

def fld(m):
 if m in (3,5,7):
  return lambda x,y:(x+y)%m,lambda x,y:(x*y)%m
 assert m in (2,4,8)
 poly={2:3,4:7,8:11}[m]
 def mul(x,y):
  o=0
  while y:
   if y&1:o^=x
   y>>=1; x<<=1
   if x&m:x^=poly
  return o
 return lambda x,y:x^y,mul

def expand(a,b,s=1):
 return Counter({(x,y):s*xs*ys for x,xs in a.items() for y,ys in b.items()})

def tape(m,w,rows,cols,words):
 add,mul=fld(m)
 assert len(set(rows))==len(set(cols))==len(set(words))==m*m
 code=[[add(mul(a,l),b) for l in range(w-1)] for a,b in words]
 for i in range(len(rows)):
  for j in range(i): assert sum(x==y for x,y in zip(code[i],code[j]))<=1
 shared={}
 for l,v in product(range(w-1),range(m)):
  a={ (r,l):1 for i,r in enumerate(rows) if code[i][l]==v}
  b={ (c,l):1 for i,c in enumerate(cols) if code[i][l]==v}
  assert len(a)==len(b)==m
  shared[l,v]=(a,b,expand(a,b))
 for i,r in enumerate(rows):
  c=cols[i];p={(r,w-1):1};q={(c,w-1):-1}
  for j in range(len(rows)):
   if j==i: continue
   hit=[l for l in range(w-1) if code[i][l]==code[j][l]]
   if hit:
    l=hit[0]
    p[rows[j],l]=1;q[cols[j],l]=1
  S=[shared[l,code[i][l]] for l in range(w-1)]
  u=expand(p,q,-1)
  for _,_,x in S: u.update(x)
  goal={((r,l),(c,l)):1 for l in range(w)}
  E={}
  for key,val in u.items():
   a,b=key
   if a[0]==r and b[0]==c:continue
   if rows.index(a[0])==cols.index(b[0]):assert val==0
   assert abs(val)<=1
   if val:E[key]=val
  assert {k:v for k,v in u.items() if v and k not in E}==goal
  u.subtract(E)
  assert dict(+u)==goal and not -u
  yield r,c,S,(p,q),E

def M(x,y):
 return (x[0]*y[0]+x[1]*y[2],x[0]*y[1]+x[1]*y[3],x[2]*y[0]+x[3]*y[2],x[2]*y[1]+x[3]*y[3])
def plus(x,y,s=1):return tuple(a+s*b for a,b in zip(x,y))
def lin(f,bank):
 out=(0,)*4
 for x,s in f.items(): out=plus(out,bank[x],s)
 return out
def mul_eval(a,b,X,Y):return M(lin(a,X),lin(b,Y))
def physical():
 n=16;w=3;seen=set();cache={};uses=Counter()
 reverse=missing_mix=0
 rand=Random(8926209)
 X={k:tuple(rand.randint(-4,4) for _ in range(4)) for k in product(range(n),range(w))}
 Y={k:tuple(rand.randint(-4,4) for _ in range(4)) for k in product(range(n),range(w))}
 for offset in range(n):
  a,b=((1,2),(4,8),(3,12))[offset%3]
  H={0,a,b,a^b}
  left=set(range(n))
  while left:
   s=min(left)
   rows=sorted(s^h for h in H);left.difference_update(rows)
   cols=[r^offset for r in rows]
   words=list(product(range(2),repeat=2));rand.shuffle(words)
   for i,j,S,(p,q),E in tape(2,w,rows,cols,words):
    assert (i,j) not in seen;seen.add((i,j))
    start=(0,)*4
    for a0,b0,_ in S:start=plus(start,mul_eval(a0,b0,X,Y))
    start=plus(start,mul_eval(p,q,X,Y),-1)
    final=rev=only_same=start
    for (x,y),sign in E.items():
     h=(x,y);literal=M(X[x],Y[y])
     if h not in cache:cache[h]=literal
     else:assert cache[h]==literal
     uses[h]+=1
     final=plus(final,cache[h],-sign)
     rev=plus(rev,M(Y[y],X[x]),-sign)
     if x[1]==y[1]:only_same=plus(only_same,cache[h],-sign)
    want=(0,)*4
    for v in range(w):want=plus(want,M(X[i,v],Y[j,v]))
    assert final==want
    reverse+=rev!=want;missing_mix+=only_same!=want
 assert len(seen)==n*n and all((x[0],y[0]) in seen for x,y in cache)
 assert reverse and missing_mix and max(uses.values())>1
 return dict(side=n,outputs=len(seen),bank_keys=len(uses),cross_uses=sum(uses.values()),
            repeat_keys=sum(n>1 for n in uses.values()),max_reuse=max(uses.values()),
            failure_if_swapped_banks=reverse,failure_if_missing_mixed=missing_mix)

fig={}
for m,w in ((2,2),(2,3),(3,4),(4,5),(5,5),(8,9)):
 k=m*m; meta=Counter()
 for i,j,S,p,E in tape(m,w,list(range(k)),list(reversed(range(k))),list(product(range(m),repeat=2))):
  meta['outputs']+=1
  meta['cross_terms']+=len(E)
  meta['mixed_lane_terms']+=sum(x[1]!=y[1] for x,y in E)
  meta['raw_ordered_coefficients']+=len(expand(*p))+sum(len(z) for _,_,z in S)
 fig[f'{m},{w}']=dict(meta)
res={'local':fig,'full_physical':physical()}
print(json.dumps(res,sort_keys=True))
Path(__file__).with_name('replay_affine_lane_tape_C892_result.json').write_text(json.dumps(res,indent=2)+'\n')
