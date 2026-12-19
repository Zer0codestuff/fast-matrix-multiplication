"""Finite equal-budget arithmetic search over exact global and common-factor gauges."""
from itertools import product,combinations
from collections import defaultdict,Counter
from pathlib import Path
import json,time,sys,hashlib
from F208_local_GL2_arithmetic_deformations import get,scores,witness,norm,mix,gls
from F217_global_isotropy_arithmetic_descent import shear
from F175_r45_independent_receiver_atlas import p

def sig(T):
   return tuple(tuple(tuple(R)for R in U)for U in T)
def neigh(T,d):
  for axis,n in enumerate(d):
    for u,v in product(range(n),repeat=2):
      if u==v:continue
      for c in (-1,1):
        yield (('global',axis,u,v,c),shear(T,d,axis,u,v,c))
  for ax in range(3):
    K=defaultdict(list)
    for i,W in enumerate(T):
       z,s=norm(W[ax]);K[z].append((i,s))
    for L in K.values():
       for (i,s),(j,t)in combinations(L,2):
          for G in gls():
             if max(map(abs,G))!=1:continue
             yield (('local',ax,i,j,G),mix(T,ax,i,j,G,s,t))
def run(name,tag,width,depth):
  d,T=get(name);old,_,_=scores(T);tt=time.perf_counter();print('base',old,flush=True)
  start=(sum(old),old);states=[(T,start,[])];seen={sig(T)};D=[];best=start;ct=Counter()
  for k in range(depth):
    next0=[]
    for T,S0,path in states:
       for move,X in neigh(T,d):
          s=sig(X)
          if s in seen:continue
          seen.add(s);ct['tried']+=1
          v,nv,ns=scores(X);key=(sum(v),v)
          if key[0]>min(S0[0]+2,best[0]+3):continue
          ct['passed']+=1
          if key<best:
             best=key;a=f'3x3x9_m63_Q_F218-{best[1][0]}-{best[1][1]}-{tag}.txt.gz'
             D.append(dict(pass0=k,path=path+[move],ledger=best[1],naive=nv,scales=ns,sha=witness(X,d,a),archive=a));print(D[-1],flush=True)
          next0.append((X,key,path+[move]))
    next0.sort(key=lambda z:(z[1],str(z[2])));states=next0[:width]
    print('round',k,'stats',ct,'front',len(states),'rank-ledger',best,'seconds',time.perf_counter()-tt,flush=True)
    (p/f'F218-MATCHED-ARITHMETIC-BEAM-{tag}.json').write_text(json.dumps(dict(records=D,best=best,source=name,baseline=old,bounds=dict(beam=width,depth=depth),statistics=ct,seconds=time.perf_counter()-tt,scope='Finite seeded equal-choice beam with exact matrix-product isotropy and common-factor term gauges. Candidate algorithm always exact; arithmetic budget via named signed CSE. Not a global optimum.'),indent=2)+chr(10))
    if not states:break
if __name__=='__main__':run(sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]))
