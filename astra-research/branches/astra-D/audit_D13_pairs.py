"""Independent exact-modular direction-rank screen on D13."""
from pathlib import Path
from verify_tensor import read
from invariant_gauge import val3,norm
import math,json
import numpy as np
F=Path('FMM-D13-313-35-dirty-scheme.json');d,T,_,_,h=read(F)
P=65521
G=[norm(f,w)[1] for w,*f in T]
D=[d[k]*d[(k+1)%3] for k in range(3)]
K=[]
for k in range(3):
    i,j=(k+1)%3,(k+2)%3
    a=np.zeros((len(G),D[i]*D[j]),np.int64)
    for t,F in enumerate(G):
        for u,v in F[i]:
            for x,y in F[j]:a[t,u*D[j]+x]=(v*y)%P
    basis={};v=0;cols=[]
    for z in range(a.shape[1]):
        k0=np.flatnonzero(a[v:,z])
        if not len(k0):continue
        j0=v+int(k0[0]);a[[v,j0]]=a[[j0,v]]
        s=pow(int(a[v,z]),-1,P)
        a[v+1:,z:]=(a[v+1:,z:]-(a[v+1:,z]*s%P)[:,None]*a[v,z:][None,:])%P
        v+=1;cols.append(z)
        if v==len(G):break
    K.append(dict(leftout_axis=k,rank_mod_prime=v,prime=P,minor_cols=cols))
Path('audit_D13_pairs_result.json').write_text(json.dumps(dict(source=h,ranks=K),indent=2)+'\n')
print([(x['leftout_axis'],x['rank_mod_prime'])for x in K])
