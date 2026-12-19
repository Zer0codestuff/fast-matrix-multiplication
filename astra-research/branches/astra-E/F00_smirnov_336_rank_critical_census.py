"""Rank lower for every small Smirnov subpacket found by a lossless screen."""
import json,sys,time
from pathlib import Path
from itertools import combinations
from random import Random
from collections import Counter
from math import comb
from flint import fmpq,fmpq_mat,nmod_mat
import numpy as np
from koszul_collision_packet_bounds import koszul,P
from E80_smirnov_336_exact_flip import native
B=Path(__file__).parent
def run(src):
  shp,T,_=native(22);D=json.loads((B/src).read_text());Q=D['all_mode_deficient_subsets']
  pair_ranks=[fmpq_mat([[x*y for x in t[a]for y in t[b]]for t in T]).rank()
              for a,b in combinations((1,2,3),2)]
  assert pair_ranks==[40]*3
  rng=Random(62011);rg=np.random.default_rng(9987);out=[];tm=time.perf_counter()
  def qp(x):return fmpq(str(x))
  for d,t in enumerate(Q):
    ids=t['ids'];r=len(ids)-1;spec=t['span'];G=[j for j in range(3)if spec[j]==r]
    if d%1000==0:print(d,Counter(x['status']for x in out),time.perf_counter()-tm,flush=True)
    if len(G)>=2:
      b,c=G[:2];a=3-b-c
      H=[]
      for j in (b,c):
         db=[tuple(T[l][j+1][h] for l in ids)for h in range(len(T[0][j+1]))]
         w=[]
         for v in db:
            if fmpq_mat(w+[v]).rank()>len(w):w.append(v)
            if len(w)==r:break
         assert len(w)==r;H.append(w)
      Y,Z=H
      keep=[]
      for N in H:
         O,rr=fmpq_mat(N).rref();assert rr==r
         pivs=[next(j for j in range(r+1) if O[i,j]) for i in range(r)]
         v=next(j for j in range(r+1) if j not in pivs)
         keep.append(tuple(sorted([v]+[k for i,k in enumerate(pivs) if O[i,v]])))
      if not set(keep[0])&set(keep[1]):
         out.append(dict(**t,status='critical/singular pencil',omits=keep,modes=(a,b,c)));continue
      L=[fmpq_mat([[sum(qp(T[u][0])*T[u][a+1][i]*b[j]*c[j]for j,u in enumerate(ids))for c in Z]for b in Y])
         for i in range(len(T[0][a+1]))]
      L=[x for x in L if x!=fmpq_mat(r,r)]
      for z in range(len(L)+40):
         f=[int(j==z)for j in range(len(L))]if z<len(L)else[rng.randrange(-4,5)for _ in L]
         S=sum((w*q for w,q in zip(L,f)if q),fmpq_mat(r,r))
         if S.det():break
      else:out.append(dict(**t,status='no invertible found',omits=keep,modes=(a,b,c)));continue
      X=S.inv();L0=[C*X for C in L]
      for i,j in combinations(range(len(L)),2):
         K=L0[i]*L0[j]-L0[j]*L0[i]
         if K!=fmpq_mat(r,r):
            u,v=next((u,v)for u in range(r)for v in range(r)if K[u,v])
            out.append(dict(**t,status='critical/noncommuting pencil',modes=(a,b,c),slice=f,minor=(i,j,u,v,str(K[u,v]))));break
      else:out.append(dict(**t,status='commuting',modes=(a,b,c),slice=f));continue
      continue
    # Unequal nontrivial projected concise ranks; use rational rank pivots, then
    # exact modular lower bounds in the three Koszul orientations.
    L=[]
    for j in range(3):
       db=[tuple(T[l][j+1][h]for l in ids)for h in range(len(T[0][j+1]))];w=[]
       for v in db:
          if fmpq_mat(w+[v]).rank()>len(w):w.append(v)
          if len(w)==spec[j]:break
       assert len(w)==spec[j];L.append(w)
    w0=[int(T[i][0].numerator)*pow(T[i][0].denominator,-1,P)%P for i in ids]
    U=np.zeros(spec,dtype=np.int64)
    for i,w in enumerate(w0):
       a,b,c=[[q[i]for q in X]for X in L]
       U=(U+w*(np.multiply.outer(np.multiply.outer(a,b)%P,c)%P))%P
    status='unresolved';note=None
    for j in range(3):
       K=np.moveaxis(U,j,0);a,b,c=K.shape
       for k in range(1,a-1):
          den=comb(a-1,k)
          if min(comb(a,k)*b,comb(a,k+1)*c)<=r*den:continue
          z=nmod_mat(koszul(K,k).tolist(),P).rank()
          if z>r*den:status='critical/Koszul';note=(j,k,z,den);break
       if note:break
    out.append(dict(**t,status=status,koszul=note))
    
  J=dict(source=src,rank_pair=pair_ranks,dists=Counter(x['status']for x in out),results=out)
  (B/f'F00-SMIRNOV-336-critical-census-{len(Q)}.json').write_text(json.dumps(J,indent=2)+'\n')
  print(J['dists'],flush=True)
if __name__=='__main__':run(sys.argv[1])
