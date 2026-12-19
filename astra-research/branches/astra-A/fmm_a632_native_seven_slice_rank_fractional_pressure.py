"""Finite line-weight LP: a certificate uses integer weights and exact Walsh verification."""
import itertools, json, time, sys
import numpy as np
from scipy.optimize import linprog
from fmm_a481_macro_one_block_flag_projection import makemacro
from fmm_a478_coupled_macro_substitution_closure import rank

A=json.load(open('FMM-A480-heterogeneous-macro-exterior-size7.json'))['classes']
T=json.load(open('FMM-A467-local-mm-core-physical-gauge-orbits.json'))['cores'][3]['canonical_slots']
P=list(itertools.permutations(range(4)))
n=64**3
parity=np.array([i.bit_count()%2 for i in range(n)],dtype=np.int8)
def fwht(arr):
 arr=arr.copy()
 for lev in range(18):
  q=arr.reshape(-1,2,1<<lev)
  x=q[:,0,:].copy();y=q[:,1,:].copy()
  q[:,0,:]=x+y;q[:,1,:]=x-y
 return arr
def bcanon(b):
 B=[b&63,(b>>6)&63,(b>>12)&63,0]
 return min((B[i]^B[l])|((B[j]^B[l])<<6)|((B[k]^B[l])<<12) for i,j,k,l in P)
Q=[]
for a in range(64):
 for b in range(a,64):
  for c in range(b,64):
   d=a^b^c
   if d>=c and (a or b or c):Q.append((a,b,c,d))
QL=np.array([[q[i]|(q[j]<<6)|(q[k]<<12) for i,j,k,_ in P] for q in Q],dtype=np.int32)
def ranklist(case):
 d,Z,_=makemacro(T,A[case]['rep']);sx,b,sr=Z;r=[]
 for a in range(64):
  rows=[0]*d[0]
  for x,y,z in zip(*Z):
   if (y&a).bit_count()%2:
    while x:
     u=x&-x;rows[u.bit_length()-1]^=z;x^=u
  r.append(rank(rows))
 return d,Z,np.array(r,dtype=np.int64)
def solve(case,seconds):
 dims,Z,local=ranklist(case);rr=np.array([sum(local[x] for x in q) for q in Q],dtype=np.int64)
 b0={bcanon(x<<(6*i)) for i in range(3) for x in Z[1]};b0|={bcanon(v|(v<<6)|(v<<12)) for v in Z[1]};R=[];V={};start=time.monotonic();best=0
 for itr in range(14):
  new=sorted(b0-set(V))
  for b in new:V[b]=len(R);R.append(parity[b&QL].sum(axis=1)/24)
  remain=seconds-(time.monotonic()-start)
  if remain<=1:break
  result=linprog(-rr,A_ub=np.asarray(R),b_ub=np.ones(len(R)),bounds=(0,None),method='highs',options={'time_limit':min(remain,14)})
  if not result.success: print('STOP',case,result.status,result.message,flush=True);break
  # Exact replay on rounded integer weights, with no inherited tolerance.
  mass=np.maximum(0,np.rint(result.x*10**8).astype(np.int64))
  W=np.zeros(n,dtype=np.int64)
  for i in np.flatnonzero(mass):np.add.at(W,QL[i],mass[i])
  S=int(W[1:].sum());dual=fwht(W);active=(S-dual)//2
  maxactive=int(active.max());num=24*int(np.dot(mass,rr));ratio=num/maxactive
  print('STEP',case,itr,len(R),len(Q),len(np.flatnonzero(mass)),round(-result.fun,8),num,maxactive,round(ratio,8),flush=True)
  if ratio>best:
   best=ratio
   with open(f'FMM-A632-native-seven-{case}-best-pressure.json','w') as f:json.dump(dict(case=case,local_rank=local.tolist(),weights=[(Q[i],int(mass[i])) for i in np.flatnonzero(mass)],target=num,max_active=maxactive,ratio=ratio),f)
  if num>27*maxactive:break
  J=np.flatnonzero(active>24*10**8+1000)
  if not len(J):break
  k=min(2500,len(J))
  pool=J[np.argpartition(active[J],-k)[-k:]]
  for w in sorted(pool,key=lambda u:int(active[u]),reverse=True):
   b=bcanon(int(w))
   if b not in V:b0.add(b)
   if len(b0)>=len(V)+80:break
  if len(b0)==len(V):break
for case in (23,24):solve(case,int(sys.argv[1]) if len(sys.argv)>1 else 28)
