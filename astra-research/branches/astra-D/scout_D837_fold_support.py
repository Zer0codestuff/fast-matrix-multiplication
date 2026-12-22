import numpy as np
import sys
from itertools import combinations_with_replacement
from collections import defaultdict
from pathlib import Path
D=np.array(list(combinations_with_replacement(range(16),2)));d0,d1=D.T
M=len(D);DG={(a,b):k for k,(a,b)in enumerate(D)}
F=np.load(f'scout-D837-marked-sixth-support-{sys.argv[1]}.npz');den=F['den'];mult=F['mult'];Hs=[F['h'+str(i)]for i in range(392)];H0=[F['b'+str(i)]for i in range(392)]
K=np.zeros(M*M,dtype=np.int64);J=K.copy()
for i,h in enumerate(Hs):K[h]=i;J[h]=np.arange(len(h))
A1=np.zeros((M,M),dtype=np.int64);A2=A1.copy()
for i,(a,b)in enumerate(D):
 for j,(c,d)in enumerate(D):
  if a==b and c==d:
   A1[i,j]=A2[i,j]=DG[tuple(sorted((a,c)))]
  else:A1[i,j]=i;A2[i,j]=j
# full gather with exact transfer on both legs
B0=[np.zeros_like(H) for H in H0]
for h,P in zip(Hs,H0):
 a,b=h//M,h%M
 i=A1[a[:,None],a[None,:]]*M+A1[b[:,None],b[None,:]]
 j=A2[a[:,None],a[None,:]]*M+A2[b[:,None],b[None,:]]
 assert (K[i]==K[j]).all()
 w=(16*mult[h][:,None]*mult[h][None,:])//(mult[i]*mult[j])
 assert (w*(mult[i]*mult[j])==16*mult[h][:,None]*mult[h][None,:]).all()
 kb=K[i];ki=J[i];kj=J[j];v=w*P
 for m in set(kb.flatten()):
  ok=kb==m;np.add.at(B0[m],(ki[ok],kj[ok]),v[ok])
Z=[]; den*=16
for h,R in zip(Hs,B0):
 sig=np.sqrt(mult[h]);mat=R*sig[:,None]*sig[None,:]/den
 Z.append(np.linalg.eigvalsh(mat)[-1])
print('largest',sorted(Z,reverse=True)[:30]);print([(i,len(Hs[i]),Z[i])for i in np.argsort(Z)[-15:][::-1]])
np.savez(f'scout-D837-balanced-marked-sixth-support-{sys.argv[1]}.npz',den=den,mult=mult,**{'b'+str(j):A for j,A in enumerate(B0)},**{'h'+str(j):h for j,h in enumerate(Hs)})
