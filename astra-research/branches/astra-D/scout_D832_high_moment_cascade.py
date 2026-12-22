import numpy as np
from itertools import product, permutations
from verify_D823_DPS48_stochastic_rounding_variance import load
from pathlib import Path
import json
from math import gcd,lcm
G=list((p,(1,*s)) for p in permutations(range(4)) for s in product((1,-1),repeat=3))
P=np.array([p for p,s in G],int);S=np.array([s for p,s in G],int); PP=np.argsort(P,axis=1);j0=P[:,0]

def evaluations(a,U,form):
 if form=='L':
  # first axis common S, second external R
  i=4*PP[None,:,:,None]+PP[:,None,None,:]
  ss=S[np.arange(192)[:,None],PP]
  t=(a[i]*ss[None,:,:,None]*ss[:,None,None,:]).reshape(192,192,16)@U.T
 else:
  # first axis common S, second external T
  i=4*PP[:,None,:,None]+PP[None,:,None,:]
  ss=S[np.arange(192)[:,None],PP]
  t=(a[i]*ss[:,None,:,None]*ss[None,:,None,:]).reshape(192,192,16)@U.T
 return t

def primitive(v):
 v=v.copy();d=gcd(*v);return v//d

def lead(a,b,U,V,W,exps):
 A=evaluations(a,U,'L');B=evaluations(b,V,'R');na=a@a;nb=b@b
 NA=np.abs(A).astype(float)/(na**.5);NB=np.abs(B).astype(float)/(nb**.5)/4;WW=np.abs(W).astype(float)/4
 Z=[]
 for p in exps:
  E=np.stack([sum0[:,j0==j,:].sum(axis=1)for j in range(4)],axis=1) if False else None
  aa=np.stack([(NA[:,j0==j,:]**p).sum(axis=1)for j in range(4)],axis=1)
  bb=np.stack([(NB[:,j0==j,:]**p).sum(axis=1)for j in range(4)],axis=1)
  z=np.einsum('spt,sqt,pqt->',aa,bb,WW**p,optimize=True)/192**3
  Z.append(float(z))
 return Z

def main():
 T=load();U,V,W=[np.array([t[i] for t in T],object)for i in range(3)]
 U=U.astype(np.int64);V=(4*V).astype(np.int64);W=(4*W).astype(np.int64).reshape(48,4,4).transpose(2,1,0)
 keys=set();out=[];EE=[4,5,6,7,8,9,10,12,14,16]
 for t in range(48):
  for p,q in product(range(4),repeat=2):
   if not W[p,q,t]:continue
   r=list(range(4));r[0],r[p]=r[p],r[0];s=list(range(4));s[0],s[q]=s[q],s[0]
   a=primitive(U[t].reshape(4,4)[r,:].reshape(-1));b=primitive(V[t].reshape(4,4)[:,s].reshape(-1))
   if (tuple(a),tuple(b)) in keys:continue
   keys.add((tuple(a),tuple(b)))
   L=lead(a,b,U,V,W,EE);out.append(dict(term=t,p=p,q=q,a=a.tolist(),b=b.tolist(),moments=L))
  if t in [7,15,23,31,39,47]:print(t, [(p,round(max(x['moments'][i] for x in out),7))for i,p in enumerate(EE)],flush=True)
 Path('scout-D832-high-moment-cascade.json').write_text(json.dumps(dict(moment_orders=EE,fixtures=out),indent=2)+'\n')
if __name__=='__main__':main()
