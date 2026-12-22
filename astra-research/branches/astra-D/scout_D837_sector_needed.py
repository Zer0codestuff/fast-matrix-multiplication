import numpy as np
from itertools import combinations_with_replacement
D=np.array(list(combinations_with_replacement(range(16),2)));d=((D//4)==0).sum(axis=1);e=((D%4)==0).sum(axis=1);M=len(D)
Cs=[]
for i in [0,1]:
 F=np.load(f'scout-D837-balanced-marked-sixth-support-{i}.npz');den=F['den'];mu=F['mult'];c=np.zeros((9,9))
 for j in range(392):
  h=F[f'h{j}'];m=np.sqrt(mu[h]);G=F[f'b{j}']*m[:,None]*m[None,:]/den; sector=3*d[h//M]+e[h%M]
  for p in range(9):
   for q in range(9):
    g=G[np.ix_(sector==p,sector==q)]
    if g.size:
     c[p,q]=max(c[p,q],np.linalg.eigvalsh(g)[-1] if p==q else np.linalg.svd(g,compute_uv=False)[0])
 Cs.append(c)
z=np.linspace(0,1,501);x=np.stack([1-z,np.sqrt(2*z*(1-z)),z],axis=1);V=np.einsum('ip,jq->ijpq',x,x).reshape(501,501,9)
for v in [1.2073,1,.95,.90,.8,.7,.5]:
 Cs[0][8,8]=v;R=(np.sum((V@Cs[0])*V,axis=2)*z[:,None]+np.sum((V@Cs[1])*V,axis=2)*(1-z[:,None]));k,l=np.unravel_index(R.argmax(),R.shape);print(v,R[k,l],z[k],z[l])
Cs[0][8,8]=1.208;R=(np.sum((V@Cs[0])*V,axis=2)*z[:,None]+np.sum((V@Cs[1])*V,axis=2)*(1-z[:,None]))
for m0 in [.75,.8,.82,.84,.85,.86,.88,.90,.92,.94]:
 print('th',m0, R[z<=m0,:].max(), R[:,z<=m0].max(), 9*.322*(1-m0/2)**2)
for q in [.2,.25,.3,.4,.5,.6,.7,.8]:
 for m0,n0 in [(.85,.85),(.90,.85),(.88,.82),(.85,.82),(.88,.80)]:
  print('weight',q,m0,n0,.322*(1+1/q)**2*(q*m0+1-m0)*(q*n0+1-n0))
