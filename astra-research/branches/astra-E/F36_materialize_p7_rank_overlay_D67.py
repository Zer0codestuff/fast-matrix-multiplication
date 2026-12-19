"""Exact physical composition with a two-sided high-column dyadic contraction reduction."""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import accumulate,product
from math import gcd,lcm
from pathlib import Path
import hashlib,json,sys,time
from sympy import Matrix,eye
p=Path(__file__).parent;D=p.parent/'astra-D';sys.path.insert(0,str(D))
from audit_D62_materialize_full_p7_atlas import Q,A,groups,S,exact,save,orient,PATHS,P
from audit_D57_materialize_missing_axis_shear import group_maps
from audit_E_F03_common_factor import profile
from audit_D51_materialize_integral import dense
from verify_tensor import read as brentread
ROOT=D.parents[2]
PATHS.update({(22,23,23):ROOT/'.local/odd1/22x23x23_m5700_Q.txt.gz',(22,23,24):p/'22x23x24_m6120_Q_F34-direct-append.txt.gz'})
def combine(S,T,u,v):
 J=defaultdict(F)
 for men,h in ((S,u),(T,v)):
  for i,s in men:J[i]+=s*h
 return tuple(sorted((i,x)for i,x in J.items()if x))
def ratio(S,T):
 s,t=dict(S),dict(T)
 if not s or set(s)!=set(t):return None
 k=min(s);q=F(t[k])/s[k]
 return q if all(t[j]==q*v for j,v in s.items())else None
def block(V):return [((i,k),v)for i,R in enumerate(V)for k,v in R]
def getmaps(T,g,W,offs,shape,clip):
 k,V=group_maps(T,g,W,offs,shape,clip);a,b,c=k;start=clip[g[0]][2]
 channel_names=[(t,u)for t in g for u in range(clip[t][2])];assert len(channel_names)==c
 R=[[V[1][x*c+h]for x in range(b)]for h in range(c)];S=[[V[2][h*a+x]for x in range(a)]for h in range(c)]
 changes=[]
 for y in range(min(clip[t][2]for t in g)-1,-1,-1):
  i,j=y,start+y
  rb,rc=ratio(block(R[i]),block(R[j])),ratio(block(S[i]),block(S[j]));old=None
  if rb is not None:
   old=R[i],R[j],S[i],S[j];S[i]=[combine(U,V,1,rb)for U,V in zip(S[i],S[j],strict=True)];which='B'
  elif rc is not None:
   old=R[i],R[j],S[i],S[j];R[i]=[combine(U,V,1,rc)for U,V in zip(R[i],R[j],strict=True)];which='C'
  if old is None:continue
  def dyads(rows):
   H=defaultdict(F)
   for A,B in rows:
    for (a0,u),(b0,v)in product(block(A),block(B)):H[a0,b0]+=u*v
   return {k:x for k,x in H.items()if x}
  ref=dyads([(old[0],old[2]),(old[1],old[3])]);alt=dyads([(R[i],S[i])]);assert ref==alt
  changes.append(dict(tail=y,channels=[i,j],proportional=which,ratio=str(rb if rb is not None else rc),verified_pairs=len(ref)))
  R.pop(j);S.pop(j);channel_names.pop(j);c-=1
  if not ref:R.pop(i);S.pop(i);channel_names.pop(i);start-=1;c-=1
 return (a,b,c),[V[0],[R[h][i]for i,h in product(range(b),range(c))],[S[h][i]for h,i in product(range(c),range(a))]],changes

def emit(leaves,mapping):
 den=[lcm(*(F(z).denominator for k in M for i,z in k))for M in mapping]
 Ma=[[[ (j,int(z*d))for j,z in h]for h in M]for M,d in zip(mapping,den)]
 for w,S in leaves:
  V=[]
  for X,M,dx in zip(S,Ma,den,strict=True):
   R=defaultdict(int)
   for i,z in X:
    for j,c in M[i]:R[j]+=z*c
   T=sorted((j,z)for j,z in R.items()if z)
   assert T
   d=gcd(*(z for j,z in T));d=d if T[0][1]>0 else -d;V.append(tuple((j,z//d)for j,z in T));w*=F(d,dx)
  yield w,tuple(V)

def run(shape):
 t=time.time();r0=140920
 Z=next(z['final']for z in json.loads((D/'audit_D67_p4_seed_joint_p2_p7_result.json').read_text())if tuple(z['orientation'])==shape)
 G=[Matrix(x)for x in Z['gauges']];I=[g.inv()for g in G];T=[];W=Z['partitions']
 for U in A:
  J=[I[j]*Matrix(Q[j],Q[(j+1)%3],lambda a,b: U[j].get((a,b),0))*G[(j+1)%3]for j in range(3)]
  T.append(tuple({(a,b):F(str(S[a,b]))for a,b in product(range(S.rows),range(S.cols))if S[a,b]}for S in J))
 assert exact(T)==3136;assert tuple(map(sum,W))==shape;offs=[list(accumulate((0,*x)))for x in W];V=profile(T,W)
 pri=dict(zip(((a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)),map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True))
 H=[];L={};files={};N=0
 for g in groups:
    K,M,C=getmaps(T,g,W,offs,shape,V);k=tuple(sorted(K));r=pri[k];N+=r
    if K not in L:
       j='x'.join(map(str,k))+f'_m{r}'
       if j in P:
          f=P[j];d,U=orient(dense(f),K);signature=hashlib.sha256(f.read_bytes()).hexdigest()
       else:
          f=PATHS[k];d,Y,_,layout,signature=brentread(f);assert layout=='trace';d,U=orient((d,[(w,(X,Y,Z))for w,X,Y,Z in Y]),K)
       assert d==K and len(U)==r,(d,K,len(U),r);L[K]=U;files[K]=(str(f.relative_to(ROOT)),signature)
    H.append((g,K,M,C,r))
 assert N==r0,N
 record=[]
 def out():
  for g,K,M,C,r in H:
    s=0
    for w,U in emit(L[K],M):yield w,U;s+=1
    assert s==r;z=dict(group=g,shape=K,count=r,channel_rank_changes=C,leaves=files[K]);record.append(z);print(z,time.time()-t,flush=True)
 name='x'.join(map(str,shape))+f'_m{N}_Q_F36-channel-rank-p7'
 cs=save(p/(name+'.txt.gz'),shape,N,out())
 J=dict(source=S['file'],shape=shape,rank=N,baseline_D67=Z['rank'],outer_exact=3136,ga=Z['gauges'],widths=W,groups=record,artifact=name+'.txt.gz',sha256_uncompressed=cs,seconds=time.time()-t)
 (p/(name+'-certificate.json')).write_text(json.dumps(J,indent=2)+'\n');print(cs,time.time()-t,flush=True)
if __name__=='__main__':run(tuple(map(int,sys.argv[1].split(','))))
