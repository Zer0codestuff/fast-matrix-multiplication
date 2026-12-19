"""Exact outer masks for uniform grouped tail families (fixed base and one extra dimension)."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import product
from time import perf_counter
import json
from E48_outer_flag_gauges import read as outer_read,mask_axis
from five_cut_transport import ROOT
p=Path(__file__).parent
def run():
  n=(2,4,7);f='known/section7/2x4x7-r46-perminov_ZT-b97b60c.json'
  S=next(v for v in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if v.get('file')==f);T=outer_read(n,S)
  H=defaultdict(list)
  for t,X in enumerate(T):
     a=[F(str(v))for v in list(X[0])];z=next(x for x in a if x)
     H[tuple(x/z for x in a)].append(t)
  O=list(H.values());assert len(O)==23 and all(len(K)==2 for K in O)
  W=[]
  def counts(mask,m):
      return tuple(Counter(sum(not bool(mask>>k&1)for k in G)if m==2 else int(any(not bool(mask>>k&1)for k in G))for G in O).get(j,0)for j in range(3))
  for m in range(3):
      C=[]
      for a in range(n[m]):
          mask=sum((1<<j)for j,Z in enumerate(T)if not any(Z[m][a,:]) or not any(Z[(m+2)%3][:,a]))
          C.append(dict(a=a,mask=mask,counts=counts(mask,m)))
      if m<2:
          G,A=mask_axis(T,m);B=[dict(mask=mask,P=P0,counts=counts(mask,m))for mask,P0 in G[1]]
          print(m,'exact gauges',len(B),'counts',sorted(set(tuple(X['counts'])for X in B)),flush=True)
      else:B=[];A=[]
      W.append(dict(axis=m,coordinate=C,rational=B,subspaces=A));print(m,'coordinates',C,flush=True)
  (p/'F09-UNIFORM-2x4x7-TAIL-COUNTS.json').write_text(json.dumps(W,indent=2)+'\n')
if __name__=='__main__':run()
