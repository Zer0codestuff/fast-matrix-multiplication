"""Matched additional one-transfer placement sweep on the exact 2x3x4/20 source."""
from pathlib import Path
from itertools import product,combinations,permutations
from collections import Counter
import json,time,sys
from regroup_E35_band_matched import leaves,HERE,E
from compare_E35_ragged_band_lift import e35_two
sys.path.insert(0,str(E))
from E48_outer_flag_gauges import read
from five_cut_transport import ROOT
def weak(d,w):return 2*min(w,d)+int(w>=d)
def widths(n,q):
  m,z=divmod(n,q);V={}
  for H in combinations(range(q),z):
    U=tuple(m+int(i in H)for i in range(q));V[U]=0
    for i,j in permutations(range(q),2):
      if U[j]<=1:continue
      W=tuple(w+int(k==i)-int(k==j)for k,w in enumerate(U))
      V.setdefault(W,1)
  return V
def price(R,U,L):
  q=len(R);e=tuple(min(max(U[i][a]for a,b in R[i]),max(U[i][b]for a,b in R[(i+2)%3]))for i in range(3));K=tuple(sorted(e));base=L[K]
  c=base;g=base;s={}
  if K[-1]%2 and K[0]>=8 and K[0]==K[1]==K[2]-1:
    d=K[-1]//2;k=e.index(K[-1]);u=(k+1)%3;v=(k+2)%3
    x=max(U[u][b]for a,b in R[k]if U[k][a]>=e[k]-0);y=max(U[v][a]for a,b in R[v]if U[k][b]>=e[k]-0)
    w0=max(0,e[u]-x);w1=max(0,e[v]-y)
    c=min(base,e35_two(2*d+1)-max(weak(d,w0),weak(d,w1)))
    g=min(base,e35_two(2*d+1)-max(d*w0+weak(d,w1),d*w1+weak(d,w0)))
    if g<base:s=dict(leaf=e,strong=g,old=c,base=base,outgoing_hole_width=w0,incoming_hole_width=w1,both=bool(w0 and w1))
  return c,g,s
def run():
  t0=time.monotonic();L=leaves();base=dict(L);file='known/section4/2x3x4-r20-perminov_cr58_cn82_ZT_reduced-a9fd3b4.json'
  S=next(a for a in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if a.get('file')==file);q=tuple(S['format'])
  T=[tuple(tuple((i//q[(k+1)%3],i%q[(k+1)%3])for i,v in enumerate(list(V))if v)for k,V in enumerate(O))for O in read(q,S)]
  for f in ('F03-OUTER-COMMON-GROUPING-cap64-mode1.json','F06-RAGGED-VS-PUBLISHED-HOMOGENEOUS-cap64-plus-F05.json'):
    J=json.loads((E/f).read_text())
    for W in J.get('wins',J.get('largest',[])):
      K=tuple(sorted(W['dims']));base[K]=min(base[K],W['rank'])
  for W in json.loads((HERE/'B-E35-STRONG-RAGGED-BAND-REMATCH-CAP64-broad-placements.json').read_text())['wins']:
    K=tuple(W['shape']);base[K]=min(base[K],W['rank'])
  X=[tuple(map(int,l.split()))for l in (HERE/'B-E35-OUTER-MASK-BAND-CAP64-o5.rows').read_text().splitlines()]
  dims={tuple(a+x for a,x in zip(U[6:9],v,strict=True))for U in X for v in product((-1,0,1),repeat=3)if all(a+x<=64 for a,x in zip(U[6:9],v,strict=True))}
  new=[];cases=0;broad=[]
  for D in sorted(dims):
    K=tuple(sorted(D));inc=base[K];old=inc;best=inc;tape=None
    for U in product(*(tuple(widths(n,m).items())for n,m in zip(D,q,strict=True))):
      W,H=zip(*U);assert all(sum(V)==n for V,n in zip(W,D));h=sum(H)
      if h>1:continue
      cases+=1;G=[price(R,W,L)for R in T]
      r0=sum(u for u,v,e in G);r1=sum(v for u,v,e in G)
      if r0<old:old=r0
      if r1<best:
        best=r1;tape=dict(widths=W,repairs=[dict(term=i,**e)for i,(u,v,e)in enumerate(G)if e],same_width_prior=r0,redistributed_axes=h)
    if old>best:new.append(dict(shape=D,comparison=old,rank=best,saving=old-best,**tape))
  name=HERE/'B-E35-ONE-TRANSFER-SINGLE-OUTER-cap64.json'
  name.write_text(json.dumps(dict(source=file,patterns=len(dims),cases=cases,winners=sorted(new,key=lambda t:-t['saving']),seconds=time.monotonic()-t0),indent=2)+'\n')
  print(len(dims),cases,len(new),[(g['shape'],g['comparison'],g['rank'])for g in new],round(time.monotonic()-t0,1),flush=True)
if __name__=='__main__':run()
