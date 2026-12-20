#!/usr/bin/env python3
"""Deterministic finite-table membership using a reduced ordered Boolean DAG."""
from functools import lru_cache

@lru_cache(maxsize=256)
def compile_set(n,allowed):
 nodes=[];intern={}
 @lru_cache(None)
 def visit(j,V):
  if not V:return 0
  if len(V)==1<<(n-j):return 1
  a,b=(visit(j+1,tuple(x>>1 for x in V if x&1==bit)) for bit in (0,1))
  if a==b:return a
  k=(j,a,b)
  if k not in intern:
   intern[k]=len(nodes)+2;nodes.append(k)
  return intern[k]
 root=visit(0,allowed)
 return root,tuple(nodes)

def encode(C,variables,V):
 """Returns a literal forced to equal the indicated finite set predicate."""
 w=list(variables);root,nodes=compile_set(len(w),tuple(sorted(set(V))))
 H=[False,True]
 for j,a,b in nodes:
  x=w[j];va=H[a];vb=H[b]
  if type(x) is bool:q=vb if x else va
  elif va is False and vb is True:q=x
  elif va is True and vb is False:q=C.NEG(x)
  else:
   q=C.new()
   C.add(x,C.NEG(va),q);C.add(x,va,C.NEG(q))
   C.add(C.NEG(x),C.NEG(vb),q);C.add(C.NEG(x),vb,C.NEG(q))
  H.append(q)
 return H[root]
