"""Finite exact outer certificate for eight uniform one-coordinate-tail families."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import product
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
import json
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
  def act(axis,coord,t):
    Z=T[t]
    return int(any(Z[axis][coord,:]) and any(Z[(axis+2)%3][:,coord]))if coord is not None else 0
  for eps in product((0,1),repeat=3):
    frontier=[]
    for a,b,c in product(*(range(r)if e else [None] for r,e in zip(n,eps,strict=True))):
       shapes=[(max(act(0,a,t)for t in G),max(act(1,b,t)for t in G),sum(act(2,c,t)for t in G))for G in O]
       if any(w>1 for _,__,w in shapes):continue
       H=Counter(sum(g)for g in shapes)
       # Over R_even, 0/1/2/3 tails respectively cost 0, Δ, 2Δ+4, 3Δ+2d+8.
       D=[0,0,0]
       for q,(x,y,z) in [(i,Z)for i,Z in enumerate(((0,0,0),(2,4,-3),(4,8,-2),(6,14,-1)))]:
          D[0]+=H[q]*x;D[1]+=H[q]*y;D[2]+=H[q]*z
       frontier.append((D,tuple(H[i]for i in range(4)),(a,b,c)))
    frontier.sort()
    R=[];seen=set()
    for D,H,C in frontier:
       if H not in seen:
          R.append(dict(delta_polynomial=D,histogram=H,high=C));seen.add(H)
    W.append(dict(eps=eps,frontier=R,best_asymptotic=R[0]))
    print(eps,R[0],flush=True)
  (p/'F11-UNIFORM-GROUPED-TAIL-POLYNOMIALS.json').write_text(json.dumps(W,indent=2)+'\n')
if __name__=='__main__':run()
