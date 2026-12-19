"""Exact parametric pricing of the two-transfer p7 portfolio, cap96 matched controls."""
from pathlib import Path
from collections import Counter,defaultdict
from itertools import product
import sys,json,time,subprocess
import numpy as np
from F33_p7_pencil_atlas import source
from F35_p7_pencil_uneven_ab import native_axes
p=Path(__file__).parent;D=p.parent/'astra-D'
def run(cap):
 t0=time.time();dim,f,N,Q,W,_=source();J=json.loads((p/'F40-CROSS-GROUP-CHANNEL-46x92x82-f37323-add1.json').read_text());z=min(J['results'],key=lambda t:t['rank']);policy=native_axes([*J['axes'],z['gauge']],N,Q,J['widths']);wide=[b==max(J['widths'][1])for a,b in policy];assert sum(wide)==13
 def bins(v):
   K=Counter((int(h),r)for h,r in zip(wide,v,strict=True));return tuple(K[h,r]for h,r in product(range(2),range(3)))
 H=json.loads((p/'F37-P7-PRICE-INDEPENDENT-CHANNEL-ATLAS-r5-step1.json').read_text());raw={bins(x['profile']):i for i,x in enumerate(H['profiles'])};transfers={bins(h['new_ranks']):h for h in J['results']if h['changes']};C0=list(transfers);Pre=[bins(transfers[s]['raw_ranks'])for s in C0];count=bins(z['new_ranks']);current=bins(z['raw_ranks']);assert count==(2,4,4,1,2,10) and current==(1,4,5,1,2,10);print('structural bins',len(raw),count,current,flush=True)
 N0=96;K=[(a,b,c)for a in range(1,N0+1)for b in range(a,N0+1)for c in range(b,N0+1)];P=dict(zip(K,map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True));B0={k:v for k,v in P.items()if k[2]<=cap};
 def add(A,k,v):
   k=tuple(sorted(k));
   if k[-1]<=cap:A[k]=min(A[k],v)
 def extend(A):
   s=''.join(f'{a} {b} {c} {x} 1\n'for (a,b,c),x in A.items());J0=subprocess.check_output([D/'audit_E_close.run',str(cap),'pad','allranks'],input=s,text=True);return {tuple(t[:3]):t[3]for t in json.loads(J0)}
 for row in json.loads((p/'F08-RAGGED-VS-HOMOGENEOUS-FIXPOINT-cap64.json').read_text())['all']:add(B0,row['dims'],row['rank'])
 for row in json.loads((p/'F14-TWO-SIDED-COMPRESSED-STACKED-TAILS-cap64.json').read_text())['all']:add(B0,row['target'],row['rank'])
 for shape,n in [((49,96,84),153610),((32,64,57),52500),((32,48,58),41260),((49,64,40),56787),((46,92,82),140823),((47,92,82),143137),((49,96,81),151690),((10,48,17),4602)]:add(B0,shape,n)
 A=np.zeros((cap+1,cap+1,cap+1),dtype=np.int64)
 for k,v in P.items():
   if k[-1]<=cap:
      from itertools import permutations
      for s in set(permutations(k)):A[s]=v
 Z0={};Y0={};Y1={};ran=0
 rawv=np.array([v for v in raw],dtype=np.int64);bes=np.array(count,dtype=np.int64);old=np.array(current,dtype=np.int64);VV=np.array(C0,dtype=np.int64);
 for x in range(1,cap//2):
  for y in range(x+1,cap//2-x+1):
   b=2*(x+y)
   for c in range(1,cap//7+1):
    for q in range(1,(cap-7*c)//5+1):
      h=7*c+5*q;L=np.array([A[1:cap//2+1,u,2*c+q*k]for u,k in product((x,y),range(3))]);best0=np.min(rawv@L,axis=0);P0=VV@L;idx=P0.argmin(axis=0);best1=P0[idx,np.arange(L.shape[1])];ctrl=old@L;assert np.all(ctrl>=best1) and np.all(best0<=ctrl);ran+=len(best0)
      for a,(r0,r1)in enumerate(zip(best0,best1,strict=True),start=1):
        u=transfers[C0[idx[a-1]]];r2=sum(Pre[idx[a-1]][k]*int(L[k,a-1])for k in range(6));
        d=tuple(sorted((2*a,b,h)));r0,r1,r2=map(int,(r0,r1,r2));
        if r0<Y0.get(d,(10**18,None))[0]:Y0[d]=(r0,(a,x,y,c,q));
        if r1<Y1.get(d,(10**18,None,None))[0]:Y1[d]=(r1,r2,(a,x,y,c,q),u['basis'],C0[idx[a-1]]);
 for k,(v,w) in Y0.items():add(B0,k,v)
 B=extend(B0);rows=[];A2=B.copy();
 for k,(v,v0,w,g,co) in Y1.items():
    if v>=B[k]:continue
    w0=Y0[k][0];rows.append(dict(shape=k,loose_prior=P[k],old_fixed_chart=v0,old_fixed_axes_atlas=w0,old_closed=B[k],rank=v,new_params=w,basis=g,bins=co,save=B[k]-v));add(A2,k,v)
 A1=extend(A2);changed=sum(A1[k]<v for k,v in B.items());bas=max(rows,key=lambda I:I['save'])if rows else None
 out=dict(cap=cap,source=f,compared_profiles=len(raw),cross_group_distinct_bins=len(C0),pre_A_B_clip_bins=current,post_A_B_clip_bins=count,scope='same pinned leaf price table; compare homogeneous fixed point + F08/F14 and notable exact project bounds + all F37 channels on same A/B pattern, closed under ordinary padding/direct sum/Kronecker',raw_plans=ran,distinct_shapes=len(Y1),direct=len(rows),closed=changed,biggest=bas,results=sorted(rows,key=lambda w:-w['save']),secs=time.time()-t0)
 (p/f'F48-TRANSFERRED-RANK-PROFILE-PORTFOLIO-cap{cap}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items()if k!='results'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
