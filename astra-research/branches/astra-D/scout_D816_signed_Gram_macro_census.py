#!/usr/bin/env python3
"""All 4096 normalized child orientations; exact candidate certificates separate."""
from pathlib import Path
from itertools import product
from time import perf_counter
import sys,json,numpy as np
from scipy.optimize import minimize
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path('../astra-F/f303-replay').resolve()))
import check_macro_operator as R
S=list(zip(R.U,R.V,R.C));U=np.array(S)
groups=np.array([[R.state(t,g) for t in S]for g in range(4)])
K=np.einsum('gkdi,hl di->dghkl',groups,groups,optimize=True)
GG=np.einsum('tdi,udi->dtu',U,U)
BW=np.array([5/6]+[1]*6);aa=np.sqrt(np.kron(BW,BW))
ga=np.loadtxt('/dev/null') if False else np.array([(0,)+s for s in product(range(4),repeat=6)],dtype=np.int64)
def gram(G,d):
    B=np.transpose(K[d][G[:,:,None],G[:,None,:]],(0,1,3,2,4))*GG[d][None,:,None,:,None]
    return B.reshape(len(G),49,49)
def pair_opt(Q1,Q2):
    def loss(x):
       b=np.exp(np.r_[x,0.0]/2)
       g,U=np.linalg.eigh(b[:,None]*Q1*b[None,:]);h,W=np.linalg.eigh(Q2/b[:,None]/b[None,:])
       return np.log(g[-1])+np.log(h[-1]),U[:-1,-1]**2-W[:-1,-1]**2
    sn=minimize(loss,np.log(np.kron(BW,BW))[:-1],jac=True,method='BFGS',
                options={'gtol':3e-9,'maxiter':160})
    a=np.exp(np.r_[sn.x,0.0])
    P=np.linalg.eigvalsh(a[:,None]**.5*Q1*a[None,:]**.5)[-1]
    Q=np.linalg.eigvalsh(Q2/a[:,None]**.5/a[None,:]**.5)[-1]
    return (P*Q)**.25,a,P,Q
def main():
 t0=perf_counter();fixed=[]
 batch=64
 for i in range(0,len(ga),batch):
    G=ga[i:i+batch]
    Z=[gram(G,d)for d in range(3)]
    O=[]
    for d in range(3):
      k,h=(d+1)%3,(d+2)%3
      P=np.linalg.eigvalsh(Z[k]*Z[h]*aa[None,:,None]*aa[None,None,:])[:,-1]
      Q=np.linalg.eigvalsh(Z[d]/aa[None,:,None]/aa[None,None,:])[:,-1]
      O.append((P*Q)**.25)
    fixed.extend(np.array(O).T.tolist())
 print('fixed full census',len(fixed),'best',np.min(fixed),perf_counter()-t0,flush=True)
 f=np.array(fixed)
 ranges=[(int(i),int(d))for d in range(3)for i in np.argsort(f[:,d])[:120]]
 base=tuple([0,3,2,3,2,1,1]);bi=next(i for i,g in enumerate(ga)if tuple(g)==base)
 ranges += [(bi,d)for d in range(3)]
 # Add stratified survivors so the weight-specific screen is not the only selection.
 rng=np.random.default_rng(815)
 for d in range(3):
  ranges += [(int(i),d)for i in rng.choice(len(ga),48,replace=False)]
 best=(100,None);allr=[]
 for j,(i,d) in enumerate(ranges):
   I=ga[i:i+1]
   S0=[gram(I,k)[0]for k in range(3)]
   k,h=(d+1)%3,(d+2)%3
   val,a,r,s=pair_opt(S0[k]*S0[h],S0[d])
   row=dict(index=i,orientation=list(map(int,I[0])),single=d,fixed=fixed[i][d],value=val,pair=r,single_eigen=s,
            weights=[round(x*10**6)for x in a])
   allr.append(row)
   if val<best[0]:
     best=(val,row)
     print(j,val,'orientation',row['orientation'],'single',d,'spectra',r,s,flush=True)
   if j%20==0:Path('scout-D816-signed-Gram-macro-census.json').write_text(json.dumps(dict(fixed_count=len(fixed),evaluated=len(allr),best=best[1],top=sorted(allr,key=lambda x:x['value'])[:12]),indent=2)+'\n')
 Path('scout-D816-signed-Gram-macro-census.json').write_text(json.dumps(dict(fixed_count=len(fixed),evaluated=len(allr),best=best[1],top=sorted(allr,key=lambda x:x['value'])[:12]),indent=2)+'\n')
if __name__=='__main__':main()
