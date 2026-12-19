"""One arbitrary factor projection as a robust Koszul route beyond E59."""
import numpy as np
from random import Random
from itertools import product
from math import comb
from flint import nmod_mat
from collections import Counter
import json,time,sys
from pathlib import Path
from E55_shared_commutator_images import core,P
from koszul_collision_packet_bounds import koszul
p=Path(__file__).parent
def run(N):
    t0=time.perf_counter();T=np.array(core(),dtype=np.int64)%P
    rg=np.random.default_rng(692718)
    H=[]
    for i in range(7):
       x=np.zeros(7,dtype=np.int64);x[i]=1;H.append(x)
    for i in range(7):
       for j in range(i+1,7):
          for a in (-2,-1,1,2):
              x=np.zeros(7,dtype=np.int64);x[i]=1;x[j]=a;H.append(x)
    for k in range(N):H.append(rg.integers(0,P,7,dtype=np.int64))
    W=[];C=Counter()
    for x in H:
       y=next(i for i,v in enumerate(x)if v)
       S=np.zeros((6,7),dtype=np.int64)
       for r,i in enumerate(j for j in range(7)if j!=y):
          S[r,i]=1;S[r,y]=(-int(x[i])*pow(int(x[y]),-1,P))%P
       M=(S@T.reshape(7,-1)%P).reshape(6,7,7)
       K=[]
       for i in range(3):
          U=np.moveaxis(M,i,0);a,b,c=U.shape
          for j in range(1,a-1):
             z=comb(a-1,j)
             # Includes both dual sizes; never classify border rank from numeric data.
             if min(comb(a,j)*b,comb(a,j+1)*c)<=9*z:continue
             A=koszul(U,j);r=nmod_mat(A.tolist(),P).rank()
             K.append((i,j,r,z,(r+z-1)//z))
       C[max(k[-1]for k in K)]+=1;W.append(dict(x=x.tolist(),best=max(k[-1]for k in K),proof=K))
    print(C,'secs',time.perf_counter()-t0,flush=True)
    (p/'F27-E36-DIRECTION-SUBSTITUTION-SCOUT.json').write_text(json.dumps(dict(profile=C,rows=W),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
