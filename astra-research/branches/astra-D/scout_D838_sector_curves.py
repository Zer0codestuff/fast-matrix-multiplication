import numpy as np
from itertools import combinations_with_replacement
D=np.array(list(combinations_with_replacement(range(16),2)));d=((D//4)==0).sum(axis=1);e=((D%4)==0).sum(axis=1);M=len(D)
Cs=[]
for i in ["00","01","10","11"]:
 F=np.load(f'scout-D838-folded-sixth-weighted-{i}.npz');den=F['den'];mu=F['mult'];c=np.zeros((9,9))
 for j in range(392):
  h=F[f'h{j}'];m=np.sqrt(mu[h]);G=F[f'b{j}']*m[:,None]*m[None,:]/den; sector=3*d[h//M]+e[h%M]
  for p in range(9):
   for q in range(9):
    g=G[np.ix_(sector==p,sector==q)]
    if g.size:
     c[p,q]=max(c[p,q],np.linalg.eigvalsh(g)[-1] if p==q else np.linalg.svd(g,compute_uv=False)[0])
 Cs.append(c)
z=np.linspace(0,1,301);x=np.stack([1-z,np.sqrt(2*z*(1-z)),z],axis=1);V=np.einsum('ip,jq->ijpq',x,x).reshape(301,301,9)
H=np.array([np.sum((V@C)*V,axis=2)for C in Cs]);B=np.full(H.shape[1:],np.inf)
for qa in [.125,.2,.25,.3,.4,.5,.75,1,1.5,2,3,4,8]:
 for qb in [.125,.2,.25,.3,.4,.5,.75,1,1.5,2,3,4,8]:
  L=(H[0]+H[1]/qb+H[2]/qa+H[3]/(qa*qb))*(1-z+qa*z)[:,None]*(1-z+qb*z)[None,:]
  B=np.minimum(B,L)
print('worst',B.max(),np.unravel_index(B.argmax(),B.shape),flush=True)
for j in range(4):print('C',j,'\n',Cs[j])
