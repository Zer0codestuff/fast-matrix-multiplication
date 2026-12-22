#!/usr/bin/env python3
"""Bootstrap which pure chart rays can be reached by an e0 zero token and existing carriers."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product,combinations
from random import Random
import json
P=Path(__file__).parent
src=P/'../astra-D/audit_D705_rational_arithmetic_modes.py'
text=src.read_text().split('def run(n):')[0]
ns={};exec(text,ns)
Chart=ns['Chart']
def dict_sub(a,b,z):
 v=dict(a)
 for i,c in b.items():
    v[i]=v.get(i,0)-z*c
    if not v[i]:del v[i]
 return v
class Space:
 def __init__(self):self.R={}
 def reduce(self,A):
    a=dict(A)
    while a:
       i=min(a)
       if i not in self.R:return a
       a=dict_sub(a,self.R[i],a[i])
    return a
 def add(self,A):
    a=self.reduce(A)
    if a:
       i=min(a);self.R[i]={j:Q(v,a[i])for j,v in a.items()}
       return True
    return False
def fixture(n,kind):
 C=Chart();initial={'g':Q(0),'h':Q(0),'m':Q(0),'q0':Q(0),'q1':Q(1)}
 C.equation([(1,'g'),(-1,'m')],[])
 C.equation([(1,'h'),(-1,'m')],[])
 C.equation([(1,'q0'),(1,'q1')],[],1)
 C.equation([],[(1,'q0','q1')])
 for mode in ('g','h'):
    for i in range(n):
       x=(mode,'x',i);y=(mode,'y',i);z=(mode,'z',i)
       initial[x]=Q(i+1,2*i+5);initial[y]=Q(3*i-2,i+1)
       initial[z]=initial[x]*initial[y]
       u=C.equation([(1,z)],[(-1,x,y)],mode=mode)
       initial[u]=Q(0)
 if kind:
    initial['g']=initial['h']=initial['m']=Q(1)
 return C,initial
def prepare(C,values):
 X,Y=C.evaluate(values)
 U=sorted({r for r,k in X},key=str);V=sorted({c for k,c in Y},key=str)
 A={('head',i):{U.index(r):z for (r,k),z in X.items()if k==i and z}for i in C.lat}
 B={('head',i):{V.index(r):z for (k,r),z in Y.items()if k==i and z}for i in C.lat}
 for i,r in enumerate(U):A['outer',r]={i:Q(1)}
 for i,c in enumerate(V):B['outer',c]={i:Q(1)}
 stars=[(('head',k),('outer',c))for (k,c),v in C.Y.items()if isinstance(v,tuple)]
 stars+=[(('outer',r),('head',k))for (r,k),v in C.X.items()if isinstance(v,tuple)]
 return A,B,stars,len(U),len(V)
def close(A,B,stars,S):
 U=Space();V=Space()
 for a,b in S:
    U.add(A[a]);V.add(B[b])
 visited=set();change=True;steps=0
 while change:
    change=False;steps+=1
    for j,(a,b)in enumerate(stars):
       if j in visited:continue
       if not U.reduce(A[a]):
          change|=V.add(B[b]);visited.add(j)
       elif not V.reduce(B[b]):
          change|=U.add(A[a]);visited.add(j)
 return (len(U.R),len(V.R)),steps,len(visited)
def run(n,kind):
 C,initial=fixture(n,kind)
 A,B,stars,m,r=prepare(C,initial)
 H=[]
 for a,b in stars:
    H.append((close(A,B,stars,[(a,b)]),str(a),str(b)))
 z=max(H,key=lambda h:sum(h[0][0]))
 empty=close(A,B,stars,[])
 return dict(arity=n,mode=kind,axes_dims=(m,r),stars=len(stars),closure_empty=empty,best_one_pure_star_seed=z,
      reached_by_several_star_seeds=close(A,B,stars,stars[::max(1,len(stars)//5)]))
if __name__=="__main__":
 R=[]
 for n,kind in product((1,2,4,8),(0,1)):
    r=run(n,kind);print(r,flush=True);R.append(r)
 (P/'F645_EXISTING_ANCHOR_BOOTSTRAP_SCOUT.json').write_text(json.dumps(R,indent=1)+'\n')
