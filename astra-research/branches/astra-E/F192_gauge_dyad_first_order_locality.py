"""Dimension of global+all same-factor mixing tangent directions, exact modulo two primes."""
from collections import Counter,defaultdict
from itertools import product,permutations
import json,time,sys
from flint import nmod_mat
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F68_block_channel_transfer_scout import check_q
from five_cut_transport import ROOT
from F175_r45_independent_receiver_atlas import p

def cert(q,T,prime):
 d=[q[k]*q[(k+1)%3]for k in range(3)];n0=sum(d);n=len(T);N=n0*n
 norm=[];A=[]
 for h in range(3):
    K=defaultdict(list)
    for i,W in enumerate(T):
       s=next(w for w in W[h].entries()if w);K[tuple((W[h]/s).entries())].append((i,s))
    A.append(K)
 def mod(w):return int(w.numerator)*pow(int(w.denominator),-1,prime)%prime
 src=[[[(i,mod(w))for i,w in enumerate(S.entries())if w]for S in t]for t in T]
 O=[0,d[0],d[0]+d[1]];Z=[]
 for j,d0 in enumerate(q):
    for u,v in product(range(d0),repeat=2):
      J={}
      for h,W in enumerate(src):
       k=(j-1)%3;q0=q[(j+1)%3]
       for a,x in W[j]:
        if a//q0==v:J[n0*h+O[j]+u*q0+a%q0]=x
       for a,x in W[k]:
        if a%d0==u:J[n0*h+O[k]+a//d0*d0+v]=-x
      Z.append(J)
 for h,W in enumerate(src):
   for j in range(2):Z.append({**{n0*h+O[j]+a:x for a,x in W[j]},**{n0*h+O[2]+a:-x for a,x in W[2]}})
 sizes=[len(Z)];loci=[]
 for h,K in enumerate(A):
    a,b=[j for j in range(3)if j!=h]
    for L in K.values():
       for (i,s),(j,t) in permutations(L,2):
          k=mod(t/s)
          Z.append({**{n0*i+O[a]+w:k*x%prime for w,x in src[j][a]},**{n0*j+O[b]+w:-x%prime for w,x in src[i][b]}})
    sizes.append(len(Z));loci.append(Counter(map(len,K.values())))
 Q=nmod_mat(N,len(Z),prime)
 for z,J in enumerate(Z):
    for i,x in J.items():Q[i,z]=x%prime
 return dict(prime=prime,gauge_dimensions=[nmod_mat(N,s,[Q[i,j] for i in range(N)for j in range(s)],prime).rank()for s in sizes],generators=sizes,group_hist=loci)

def run():
  root=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'
  R=[];seen=set();t=time.perf_counter()
  for f in sorted(root.glob('*/3x3x9_m63*.json')):
     try:q,V=exported(f)
     except (AssertionError,ValueError,TypeError,KeyError):continue
     sig=tuple((str(w),tuple(tuple(z)for z in U))for w,U in V)
     if sig in seen:continue
     seen.add(sig);T=unpack(q,V)
     if not check_q(q,T):continue
     a=dict(source=str(f.relative_to(root)),shape=q,exact_Brent=(q[0]*q[1]*q[2])**2,modular=[])
     for prime in (251,65521):
        q0=cert(q,T,prime);a['modular'].append(q0);print(f.name,q0,'sec',time.perf_counter()-t,flush=True)
     R.append(a)
     (p/'F192-3x3x9-EXTENDED-LOCAL-GAUGE-TANGENT-CERTIFICATE.json').write_text(json.dumps(dict(records=R,scope='Lower bound dimension of exact gauge directions using elementary exact rank-decomposition changes among each group of scalar-proportional terms. This includes all three legs, global matrix-product symmetry and term gauge. Compare F190 exact modular Jacobian lower to check whether all tangent directions are generated. No global rank lower.',seconds=time.perf_counter()-t),indent=2)+chr(10))
if __name__=='__main__':run()
