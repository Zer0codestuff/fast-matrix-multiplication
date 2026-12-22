#!/usr/bin/env python3
from pathlib import Path
from itertools import product
from collections import Counter
import json,time,sys
import numpy as np
from F616_fractional_projection_cut_saturated import packing,kat,coords,marker
Wt={tuple(int(k,16) for k in f'{int(i):03x}'):(int(a),int(b)) for i,a,b in
 [x.split() for x in (Path(__file__).parent/'F641_LOOKAHEAD_GHOST_EXTENDED_PRICE_INTEGER.tsv').read_text().splitlines()[1:]]}
P=Path(__file__).parent
BIT={a:1<<(16*a[0]+4*a[1]+a[2]) for a in product(range(4),repeat=3)}
def mask(m):
    return sum(v for a,v in BIT.items() if all(mm>>rr&1 for mm,rr in zip(m,a)))
def conv(s):return (s>>8,s>>4&15,s&15)
wt=np.array([sum(v*w for v,w in zip(Wt.get(conv(s),(0,0)),(1,11**.5))) for s in range(4096)])
ell={m:k for m in product(range(1,16),repeat=3) if (k:=kat(m,None))}
ms=sorted(m for m,k in ell.items() if not any(n!=m and q>=k and all((s&t)==s for s,t in zip(n,m)) for n,q in ell.items()))
D=np.array([ell[m] for m in ms]);bm=[mask(m) for m in ms]
A=np.array([[int(all(x&y for x,y in zip(conv(s),m))) for m in ms] for s in range(4096)],dtype=np.int8)
R={}
for g,c,P0 in product(range(3),range(4),range(16)):
 t=marker[g]
 C=[sum(1<<j for j in range(4) if (P0>>(a^(c&j))&1) and not (a^(c&j)==j==t)) for a in range(4)]
 S={}
 for m in range(1,16):
    z=0
    for a in range(4):
        if m>>a&1:z|=C[a]
    S[z]=S.get(z,0)|m
 R[g,c,P0]=(C,S)
def data(s,h):
    ds=conv(s);x,y,z=conv((h>>2)*256+(h>>1&1)*16+(h&1))
    cc=(2*x+y,2*y+z,2*z+x)
    f=[R[g,c,p0] for g,(c,p0) in enumerate(zip(cc,ds))]
    ghosts=sum(v for a,v in BIT.items() if not any(all(f[g][0][a[g]]>>j[g]&1 for g in range(3)) for j in coords))
    cids=[i for i,k in enumerate(bm) if not k&ghosts]
    rowids=[];priceids=[]
    for (a,u),(b,v),(c,w) in product(*(a[1].items() for a in f)):
        si=(a<<8)|(b<<4)|c
        # A dead support never intersects a ghost-free projected top cube.
        if wt[si]==0:continue
        rowids.append((u<<8)|(v<<4)|w);priceids.append(si)
    return cids,rowids,priceids
def process(shard=0,mod=1):
 t0=time.time();counts=Counter();fail=[];good=[]
 for i,s in enumerate(sorted(set((a<<8)|(b<<4)|c for a,b,c in Wt))):
  if i%mod!=shard:continue
  for h in range(8):
    cids,rowids,priceids=data(s,h)
    weight=(3+11**.5)*wt[s]
    if cids:
        X=A[np.ix_(rowids,cids)]; b=wt[priceids]; d=D[cids]
        v,p=packing(X,b,d)
    else:v=[];p=0
    if p+1e-8>=weight:
        counts['pass']+=1
        good.append([s,h,float(p),[[cids[k],float(j)] for k,j in enumerate(v) if j>1e-8]])
    else:
        counts['fail']+=1
        fail.append([s,h,float(p),float(weight),len(cids),len(rowids)])
  if (i//mod)%100==0:print(shard,i,counts,round(time.time()-t0,2),flush=True)
 f=P/f'F643_GENERAL_PROJECTION_SCREEN_{mod}_{shard}.json'
 f.write_text(json.dumps(dict(good=good,fail=fail,counts=counts,projection_ledger=[list(m) for m in ms]),separators=(',',':'))+'\n')
 print('done',shard,mod,counts,'seconds',time.time()-t0,flush=True)
if __name__=='__main__':process(*map(int,sys.argv[1:]))
