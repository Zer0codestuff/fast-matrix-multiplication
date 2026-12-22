#!/usr/bin/env python3
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import json,time,sys
import numpy as np
from F618_general_live_state_projection_screen import data,conv,wt,Wt,ms,A,D,R,bm,BIT
from F619_integral_projection_cover import maybe_nn,target
from F633_partial_shear_filtered_projection_screen import gets,CAT0,M as RECT,nm
P=Path(__file__).parent
tr=tuple(product(range(1,16),repeat=3))
msi=np.array([a[0]*256+a[1]*16+a[2] for a in tr],dtype=np.int16)
TT=np.array(tr,dtype=np.int8).transpose()
tables=[]
coords=[(2*i+k,2*k+j,2*j+i) for i,k,j in product(range(2),repeat=3)]
for j,J in enumerate(ms):
   S=[a for a in coords if all(x>>y&1 for x,y in zip(J,a))]
   tf=np.zeros(len(tr),dtype=bool)
   for g in range(3):
       rem=[k for k in range(3) if k!=g]
       O={}
       for a in S:
          O[a[g]]=O.get(a[g],0)|(1<<(4*a[rem[0]]+a[rem[1]]))
       if len(O)!=D[j]:continue
       H=sum(O.values())
       B=np.zeros((16,16),dtype=bool)
       for u,v in product(range(1,16),repeat=2):
          target_bits=sum(1<<(4*i+k) for i,k in product(range(4),repeat=2) if u>>i&1 and v>>k&1)
          B[u,v]=bool(target_bits&~H) or any(t&target_bits and t&target_bits!=t for t in O.values())
       tf|=B[TT[rem[0]]&J[rem[0]],TT[rem[1]]&J[rem[1]]]
       active=sum(1<<e for e in O)
       tf|=((TT[g]&J[g]&~active)!=0)
       # A surviving rank-one term must be able to lower the saturated
       # flattening rank on subtraction. Its slice/dense-factor pairing
       # cannot be nonzero if all true projected monomials miss its support.
       M=np.zeros(len(tr),dtype=bool)
       for z in S:
          M|=((TT[0]>>z[0]&1)!=0)&((TT[1]>>z[1]&1)!=0)&((TT[2]>>z[2]&1)!=0)
       tf|=~M
   tables.append(tf & A[msi,j].astype(bool))
Bad=np.array(tables,dtype=bool).T
def run(s,h,limit=None):
 cids,Ri,Qi=data(s,h)
 TC,PP,AM,G=gets(s,h)
 x,y,z=conv((h>>2)*256+(h>>1&1)*16+(h&1));cc=(2*x+y,2*y+z,2*z+x)
 q0=np.zeros((3,16),dtype=np.int16)
 for g,(c,a) in enumerate(zip(cc,conv(s))):
    for b,m in R[g,c,a][1].items():
      for u in range(1,16):
        if u&m==u:
          o=0
          for i in range(4):
            if u>>i&1:o|=R[g,c,a][0][i]
          q0[g,u]=o
 pi=(q0[0,TT[0]]<<8)|(q0[1,TT[1]]<<4)|q0[2,TT[2]]
 keeps=np.nonzero(wt[pi])[0]
 classes=np.zeros(len(tr),dtype=np.int64)
 for g,j in combinations(range(3),2):
    k=3-g-j
    for a,b in product(range(4),repeat=2):
        f=np.nonzero((TT[g]==1<<a)&(TT[j]==1<<b))[0]
        if len(f)!=15:raise AssertionError
        def price(t):return Wt.get(conv(int(t)),(0,0))
        c=lambda m:price(pi[f[m-1]])
        ok=True
        for u,v in product(range(1,16),repeat=2):
           x,y=c(u);a0,b0=c(v);l,r=c(u|v)
           if not maybe_nn(x+a0-l,y+b0-r):ok=False;break
        if ok:classes[f]|=1<<(16*k+4*a+b)
 R0=np.array([RECT[conv(int(msi[i]))]for i in keeps],dtype=np.uint64)
 Extra=(R0[:,None]&np.array(TC,dtype=np.uint64)[None,:])!=0
 C=np.packbits(np.column_stack((A[np.ix_(msi[keeps],cids)],Extra)),axis=1,bitorder='little')
 B=np.packbits(np.column_stack((Bad[np.ix_(keeps,cids)],np.zeros(Extra.shape,dtype=bool))),axis=1,bitorder='little')
 CO={};Bs=tuple(map(int,D[cids]))+tuple(CAT0[x][0]for x in TC)
 for g,i in enumerate(keeps):
    co=int.from_bytes(C[g].tobytes(),'little')
    bo=int.from_bytes(B[g].tobytes(),'little')
    a,b=Wt[conv(int(pi[i]))]
    cl=int(classes[i])
    if co and ((co,bo,cl) not in CO or maybe_nn(CO[(co,bo,cl)][0]-a,CO[(co,bo,cl)][1]-b)):
         CO[(co,bo,cl)]=(a,b,int(msi[i]))
 f=[(m,B,a,b,r,C) for (m,B,C),(a,b,r) in CO.items() if not any((o&m)==m and (V&B)==V and (Q&C)==Q and (o,V,Q)!=(m,B,C) and maybe_nn(a-x,b-y) for (o,V,Q),(x,y,rr) in CO.items())]
 n=len(Bs);Ai=[[i for i,(m,B,a,b,r,C) in enumerate(f) if m>>j&1] for j in range(n)]
 C=[[j for j in range(n) if m>>j&1] for m,B,a,b,r,cl in f]
 def compare(x,y):return not maybe_nn(x[0]-y[0],x[1]-y[1])
 minpr=[]
 for ids in Ai:
    v=None
    for i in ids:
       z=f[i][2:4]
       if v is None or compare(z,v):v=z
    assert v is not None
    minpr.append(v)
 best={};steps=0
 def dfs(bs,re,choice,prevBad,used):
  nonlocal steps
  steps+=1
  if limit is not None and steps>limit:raise TimeoutError(steps)
  if maybe_nn(-re[0],-re[1]):return None
  if max(bs,default=0)<=0:return choice
  key=(bs,prevBad,used)
  old=best.get(key)
  if old is not None and not compare(old,re):return None
  best[key]=re
  idx=-1;kmin=None
  for j,b in enumerate(bs):
    if b>0:
     lo,hi=minpr[j]; c=(b*lo,b*hi)
     if not compare(c,re):return None
     k=(len(Ai[j]),-(c[0]+c[1]*11**.5))
     if kmin is None or k<kmin:kmin=k;idx=j
  for i in Ai[idx]:
    m,B,a,b,r,cl=f[i]
    if used&cl:continue
    rr=(re[0]-a,re[1]-b)
    if maybe_nn(-rr[0],-rr[1]):continue
    u=list(bs)
    for j in C[i]:
        active=(prevBad>>j&1);fresh=not active and (B>>j&1)
        u[j]=max(-int(not (active or fresh)),u[j]+int(fresh)-1)
    ret=dfs(tuple(u),rr,choice+(i,),prevBad|B,used|cl)
    if ret is not None:return ret
  return None
 ret=dfs(Bs,target(s),(),0,0)
 return dict(s=s,c=h,cuts=n,choices=len(f),nodes=steps,violator=None if ret is None else [f[i][2:5] for i in ret])
if __name__=="__main__":
 for s,w in Wt.items():
    u0=(s[0]<<8)|(s[1]<<4)|s[2]
    k=u0
    while k:
      w0=Wt.get(conv(k),(0,0))
      assert maybe_nn(w[0]-w0[0],w[1]-w0[1])
      k=(k-1)&u0
def main():
 G=json.loads((P/'F634_EXACT_FILTERED_TORUS_CERTIFICATES.json').read_text())['residual']
 T=[];t=time.time()
 for j,(s,h,*rest) in enumerate(G):
  try:r=run(s,h,limit=60000)
  except TimeoutError as e:r=dict(s=s,c=h,nodes=e.args[0],limited=True,violator=[])
  T.append(r)
  if j%10==0:
   print(j,len(T),sum(t['violator'] is None for t in T),round(time.time()-t,2),flush=True)
   (P/'F636_EXACT_TORUS_MERGED_RANK_DROP_COVER.checkpoint.json').write_text(json.dumps(T,separators=(',',':'))+'\n')
 f=P/'F636_EXACT_TORUS_MERGED_RANK_DROP_COVER.json';f.write_text(json.dumps(T,separators=(',',':'))+'\n')
 print('done',len(T),sum(t['violator'] is None for t in T),round(time.time()-t,2))
if __name__=="__main__":main()
