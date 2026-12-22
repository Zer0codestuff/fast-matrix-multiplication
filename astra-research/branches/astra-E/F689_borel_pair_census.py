#!/usr/bin/env python3
"""Exact exclusion scout over Q via mod-p upper dimensions for necessary prolongations."""
from itertools import product,combinations_with_replacement
from collections import Counter
import json,sys
P=1000003
def constraints(t, d):
  # W_AB or W_AC in A⊗C; C multiplicity label k starts at Borel-highest.
  out=[]
  for j,k in product(range(2),range(t)):
    n=d[j*t+k]
    coord=lambda i,l: (2*i+j,l*t+k)
    if n<1: out.append({coord(1,0):1})
    if n<2: out.append({coord(0,0):1,coord(1,1):-1})
    if n<3: out.append({coord(0,1):1})
  return out
def profile(t):
  seqs=[a[::-1] for a in combinations_with_replacement(range(4),t) if sum(a)<=t]
  for a in seqs:
    for b in seqs:
      if sum(a)+sum(b)==t and all(x>=y for x,y in zip(a,b)):yield a+b
def count_rank(rows):
  acc={}
  for y in rows:
    y=dict(y)
    while y:
      j=min(y);z=y[j]
      if j not in acc:
        inv=pow(z,-1,P);acc[j]={i:v*inv%P for i,v in y.items()}
        break
      for i,v in acc[j].items():
        s=(y.get(i,0)-z*v)%P
        if s:y[i]=s
        elif i in y:del y[i]
  return len(acc)
def prolong(t,d,syma):
  m,n=4,2*t
  rows=[]
  for v in constraints(t,d):
    for k in range(m if syma else n):
      row={}
      for (a,b),c in v.items():
        key=(*sorted((a,k)),b) if syma else (a,*sorted((b,k)))
        row[key]=c%P
      rows.append(row)
  total=m*(m+1)//2*n if syma else m*n*(n+1)//2
  return total-count_rank(rows)
def coerce(t,d,x):
  # F689 sheaf cuts: s support slots, twist L=O(3,0).
  s=t//2
  if t%2:return True
  if any(d[t0*t+k] for t0 in range(2) for k in range(s,t)):return False
  for c in ((a,b) for a,b in product(range(t+1),repeat=2) if a+b<=t):
    pass
  # Enumerate ordered Borel direct-sum c1 profiles with chi defect. Nonnegative length only, weakening.
  def iterator(deg,a0,b0,j,ab,bn):
    if j==s: return deg==0 and ab>=3*bn
    required=max(d[j],d[t+j])
    for a in range(a0,deg+1):
      for b in range(b0,deg-a+1):
        if required and (b>0 or a+required>3):continue
        if iterator(deg-a-b,a,b,j+1,ab+a*b,bn+b):return True
    return False
  return iterator(t,0,0,0,0,0)
def main():
  res={}
  for t in map(int,sys.argv[1:]):
    a=[(d,prolong(t,d,True),prolong(t,d,False),coerce(t,d,None)) for d in profile(t)]
    good=[(d,x,y,z) for d,x,y,z in a if min(x,y)>=3*t]
    res[t]={"total":len(a),"passed_both":len(good),"passed_sheaf":sum(e[-1] for e in good),"survivors":good}
  print(json.dumps(res,indent=2))
if __name__=='__main__':main()
