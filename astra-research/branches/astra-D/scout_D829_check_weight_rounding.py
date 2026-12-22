import numpy as np
import sys
import json
from itertools import combinations_with_replacement
from collections import defaultdict
from pathlib import Path
from scipy.optimize import minimize
D=np.array(list(combinations_with_replacement(range(16),2)));d0,d1=D.T
M=len(D);DG={(a,b):k for k,(a,b)in enumerate(D)}
F=np.load('scout-D828-twirl-blocks.npz');den=F['den'];mult=F['mult'];Hs=[F['h'+str(i)]for i in range(392)];H0=[F['b'+str(i)]for i in range(392)]
mask=lambda a,b,c,d:(1<<(a//4))^(1<<(b//4))^(1<<(4+a%4))^(1<<(4+b%4))^(1<<(4+c//4))^(1<<(4+d//4))^(1<<(8+c%4))^(1<<(8+d%4))
P=[];W=[];ks=[];E=[];Ms=[];T=[]
for h,P0 in zip(Hs,H0):
 u=h//M; v=h%M
 a,b=D[u].T;c,d=D[v].T
 def key(a,b):
  a,b=np.broadcast_arrays(a,b)
  xx=np.sort(np.array([a//16,a%16,b//16,b%16]),axis=0)
  return xx[0]*4096+xx[1]*256+xx[2]*16+xx[3]
 w=mult[h][:,None]*mult[h][None,:]
 ks.append((key((16*a+b)[:,None],(16*a+b)[None,:])*65536+key((16*c+d)[:,None],(16*c+d)[None,:])).reshape(-1))
 P.append((P0*w).reshape(-1)); W.append(w.reshape(-1))
 m=mask(a[0],b[0],c[0],d[0]);Ps=[(m&15).bit_count()//2, (m>>4&15).bit_count()//2, (m>>8).bit_count()//2];Ms.append(tuple(Ps))
 ev=lambda x,y: (x[:,None]==y[:,None])&(x[None,:]==y[None,:])&(x[:,None]!=x[None,:])
 # If all powers even in a leg, archive that leg's pair in the diagonal.
 E.append(~(ev(a,b)|ev(c,d)));T.append(np.broadcast_to(np.array(Ps)[None,None,:],(len(h),len(h),3)).reshape(-1,3))
K0=np.concatenate(ks);orig,ii=np.unique(K0,return_inverse=True);num=np.zeros(len(orig),np.int64);np.add.at(num,ii,np.concatenate(P));off=np.r_[0,np.cumsum([len(x)for x in ks])]
mk=np.concatenate(E,axis=None);Wk=np.concatenate(W,axis=None);T0=np.concatenate(T,axis=0)
Keys=sorted(set(Ms)); kinds={k:j for j,k in enumerate(Keys)};TG=np.array([kinds[m]for m in Ms]);TI=np.repeat(TG,np.diff(off))
print('orbit keys',len(orig),'nonzero',np.count_nonzero(num),'geometries',Keys,flush=True)
Pick=[Ms.index(k)for k in Keys];ns=[len(Hs[j])for j in Pick];ns0=np.array([len(h)for h in Hs]);

def cost(logw,prt=False):
 lam=np.exp(logw);w=mk*Wk*lam[TI]
 N=np.bincount(ii,w,minlength=len(num));assert (N>0).all()
 Q=(num/den/N)[ii]*w/np.sqrt(Wk)
 d=np.array([np.linalg.eigvalsh(Q[off[j]:off[j+1]].reshape(len(Hs[j]),len(Hs[j])))[-1]for j in Pick])
 if prt:print(list(zip(Keys,d)),flush=True)
 return max(d)
base=np.zeros(len(Keys));print('base',cost(base,True),flush=True)
ref=json.loads(Path('scout-D829-global-quartic-gram-natural-balance.json').read_text()); x=np.array(ref['logs']);nx=np.zeros(len(x));j=np.argsort(x)
for gap in [2,3,4,5,6,8]:
 t=x[j];nx[j]=np.r_[0,np.cumsum(np.minimum(np.diff(t),gap))]
 a=np.rint(16*np.exp(nx)).astype(np.int64)
 print(gap,cost(np.log(a)),a.tolist(),flush=True)
