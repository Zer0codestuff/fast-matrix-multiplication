#!/usr/bin/env python3
from pathlib import Path
from itertools import product
from collections import Counter
import json,time,sys
import numpy as np
from F618_general_live_state_projection_screen import data,conv,wt,Wt,ms,A,D,R,bm,BIT,mask
from F616_fractional_projection_cut_saturated import packing,kat,coords,marker
from F629_torus_tariff_and_koszul import brank
P=Path(__file__).parent
def nm(w):
    return sum(q for (a,b,c),q in BIT.items() if w[0]*(a//2-c%2)+w[1]*(b//2-a%2)+w[2]*(c//2-b%2)<=0)
L={nm(w):w for w in product(range(-4,5),repeat=3)}
M={m:mask(m) for m in product(range(1,16),repeat=3)}
CAT0={}
for m,u in M.items():
  b=kat(m,None)
  if b and (u not in CAT0 or CAT0[u][0]<b):CAT0[u]=(b,m,(0,0,0),'exact')
  S=tuple(j for j in coords if all(a>>d&1 for a,d in zip(m,j)))
  r0,_=brank(S)
  if not r0:continue
  for v,w in L.items():
     h=u&v;z=CAT0.get(h)
     if z is None or z[0]<r0:CAT0[h]=(r0,m,w,'border')
MK=np.array(list(CAT0),dtype=np.uint64)
def gets(s,h):
 q=conv(s);x,y,z=conv((h>>2)*256+(h>>1&1)*16+(h&1));C=(2*x+y,2*y+z,2*z+x)
 F=[R[g,c,p0] for g,(c,p0) in enumerate(zip(C,q))]
 ghost=sum(v for a,v in BIT.items() if not any(all(F[g][0][a[g]]>>j[g]&1 for g in range(3)) for j in coords))
 rs=[];ps=[]
 for (a,A0),(b,B0),(c,C0) in product(*(a[1].items()for a in F)):
    pi=a*256+b*16+c
    if not wt[pi]:continue
    rs.append(M[A0,B0,C0]);ps.append(pi)
 ii=np.flatnonzero((MK&np.uint64(ghost))==0)
 d=MK[ii]
 AM=(d[None,:]&np.array(rs,dtype=np.uint64)[:,None])!=0
 ct={}
 AQ=np.packbits(AM.T,axis=1,bitorder='little')
 for j,r in enumerate(ii):
   c=int.from_bytes(AQ[j].tobytes(),'little')
   kk=int(MK[r]);di=CAT0[kk][0]
   if c and (c not in ct or ct[c][0]<di):ct[c]=(di,kk,j)
 # Bitset dominance of projection constraints.
 ll=sorted(ct,key=int.bit_count);ok=[]
 for x in ll:
    k,kk,j=ct[x]
    if not any((y&x)==y and ct[y][0]>=k for y in ok):ok.append(x)
 cuts=[ct[x]for x in ok]
 if not cuts:return [],ps,np.zeros((len(rs),0),dtype=int),ghost
 return [kk for r,kk,j in cuts],ps,AM[:,[j for r,kk,j in cuts]].astype(int),ghost
def cases():
 load=lambda f:json.loads((P/f).read_text())
 closed={(r['s'],r['c'])for r in load('F624_EXACT_RANK_DROP_SUPPORT_COVER.json')if r['violator'] is None}
 default={(sum((15^((q>>(2-i)&1)<<m))<<(8-4*i)for i,m in enumerate((0,2,3))),h)for h in range(8)for q in range(8)}
 return [(r['s'],r['c'])for r in load('F624_EXACT_RANK_DROP_SUPPORT_COVER.json')if
         r['c'] and (r['s'],r['c']) not in closed|default]
if __name__=='__main__':
 T=[];t=time.time()
 print('nonpositive regions',len(L),'different cuts',len(CAT0),flush=True)
 for i,(s,h) in enumerate(cases()):
    K,ps,A,G=gets(s,h)
    D=[CAT0[k][0]for k in K]
    x,b=packing(A,wt[ps],D)
    v=(3+11**.5)*wt[s]
    T.append([s,h,b,v,[[CAT0[k],float(j)]for k,j in zip(K,x)if j>1e-8],len(K),len(ps)])
    if i%50==0:print(i,sum(r[2]+1e-8>=r[3]for r in T),round(time.time()-t,2),flush=True)
 (P/'F633_FILTERED_TORUS_PROJECTION_SCOUT.json').write_text(json.dumps(T,separators=(',',':'))+'\n')
 print('done',len(T),sum(r[2]+1e-8>=r[3]for r in T),round(time.time()-t,2))
